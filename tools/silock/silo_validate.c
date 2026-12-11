/* Read every object exposed by the Silo TOC. */
#include <silo.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <float.h>
#include <limits.h>

static unsigned long errors, passed, failed, skipped, warnings, scanned;
static int scan_arrays, validate_objects;
static void on_error(char *msg)
{
    ++errors;
    fprintf(stderr, "  Silo: %s\n", msg);
}

static void *allocate(size_t n)
{
    void *p = malloc(n ? n : 1);
    if (!p) { fprintf(stderr, "Out of memory\n"); exit(2); }
    return p;
}

static char *copy_string(const char *s)
{
    char *p = allocate(strlen(s)+1);
    strcpy(p,s);
    return p;
}

static char *join(const char *dir, const char *name)
{
    char *p = allocate(strlen(dir)+strlen(name)+2);
    sprintf(p, "%s%s%s", dir, !strcmp(dir,"/") ? "" : "/", name);
    return p;
}

/* Inspect native bytes only; never read beyond the reported allocation.
 * The statistical tests assume ordinary scientific data, not arbitrary bits. */
static void type_warning(const char *name, const char *declared, const char *likely)
{
    fprintf(stderr,"WARNING %s: possible %s data declared as %s\n",name,likely,declared);
    ++warnings;
}

static void suspect_type(const char *name, const unsigned char *p, size_t bytes, int type)
{
    size_t i, n = bytes/8, hi_good=0, lo_good=0, double_good=0;
    double hs=0, ls=0, hsq=0, lsq=0;
    if ((type==DB_FLOAT || type==DB_DOUBLE) && sizeof(float)==4 &&
        sizeof(double)==8 && FLT_RADIX==2 && FLT_MANT_DIG==24 && DBL_MANT_DIG==53 &&
        n>=32 && bytes%8==0) {
        for(i=0;i<n;++i) {
            uint64_t u;
            unsigned h,l,d;
            memcpy(&u,p+8*i,8);
            h=(unsigned)((u>>55)&255); l=(unsigned)((u>>23)&255);
            d=(unsigned)((u>>52)&2047);
            hi_good += h>=126 && h<=129;
            lo_good += l>=126 && l<=129;
            double_good += d>=1000 && d<=1046;
            hs+=h; ls+=l; hsq+=(double)h*h; lsq+=(double)l*l;
        }
        if(type==DB_FLOAT && hi_good>=0.75*n && lo_good<0.25*n &&
            double_good>=0.9*n && lsq/n-(ls/n)*(ls/n)>10*(1+hsq/n-(hs/n)*(hs/n)))
            type_warning(name,"float","double");
        if(type==DB_DOUBLE && hi_good>=0.75*n && lo_good>=0.75*n &&
            double_good<0.5*n)
            type_warning(name,"double","float");
    }
    /* Narrow signed integers packed into a wider declared type can look
     * like two small nonzero values. This is deliberately conservative.
     * Small wider integers alone are NOT evidence of a narrower type. */
    if ((type==DB_INT && sizeof(int)==4 && sizeof(short)==2) ||
        (type==DB_LONG_LONG && sizeof(long long)==8 && sizeof(int)==4)) {
        size_t width=type==DB_INT?4:8, count=bytes/width, pairs=0;
        if(count<32) return;
        for(i=0;i<count;++i) {
            if(width==4) {
                int16_t a,b;
                memcpy(&a,p+i*4,2); memcpy(&b,p+i*4+2,2);
                pairs += a!=0 && b!=0 && a>=-1024 && a<=1024 && b>=-1024 && b<=1024;
            } else {
                int32_t a,b;
                memcpy(&a,p+i*8,4); memcpy(&b,p+i*8+4,4);
                pairs += a!=0 && b!=0 && a>=-65536 && a<=65536 && b>=-65536 && b<=65536;
            }
        }
        if(pairs>=0.95*count)
            type_warning(name,width==4?"int":"long long",width==4?"short":"int");
    }
    /* Sign-extension patterns in pairs of narrow values are another
     * possible signature, but zeros and repeated constants are ambiguous. */
    if ((type==DB_SHORT && sizeof(short)==2 && sizeof(int)==4) ||
        (type==DB_INT && sizeof(int)==4 && sizeof(long long)==8)) {
        size_t width=type==DB_SHORT?4:8, count=bytes/width, extended=0, varying=0;
        int64_t prev=0;
        if(count<32 || bytes%width) return;
        for(i=0;i<count;++i) {
            int64_t v;
            if(width==4) { int32_t x; memcpy(&x,p+i*4,4); v=x; }
            else { int64_t x; memcpy(&x,p+i*8,8); v=x; }
            extended += v!=0 && (width==4 ? (v>=INT16_MIN && v<=INT16_MAX) :
                                             (v>=INT32_MIN && v<=INT32_MAX));
            varying += i!=0 && v!=prev;
            prev=v;
        }
        if(extended>=0.95*count && varying>=0.5*count)
            type_warning(name,width==4?"short":"int",width==4?"int":"long long");
    }
}

static int scan_var(DBfile *db, const char *name, const void *data)
{
    int n=DBGetVarLength(db,name), bytes=DBGetVarByteLength(db,name);
    int type=DBGetVarType(db,name);
    size_t i, width=0, bad=0, first=0;
    if(n<0 || bytes<0 || type<0) return 0;
    switch(type) {
    case DB_FLOAT: width=sizeof(float); break;
    case DB_DOUBLE: width=sizeof(double); break;
    case DB_SHORT: width=sizeof(short); break;
    case DB_INT: width=sizeof(int); break;
    case DB_LONG_LONG: width=sizeof(long long); break;
    default: return 1;
    }
    if((size_t)bytes/width!=(size_t)n || (size_t)bytes%width) {
        fprintf(stderr,"FAIL %s: inconsistent array length/type\n",name);
        return 0;
    }
    ++scanned;
    for(i=0;i<(size_t)n && (type==DB_FLOAT || type==DB_DOUBLE);++i) {
        double v=type==DB_FLOAT?((const float*)data)[i]:((const double*)data)[i];
        if(!isfinite(v)) { if(!bad) first=i; ++bad; }
    }
    suspect_type(name,data,(size_t)bytes,type);
    if(bad) fprintf(stderr,"FAIL %s: %zu NaN/Inf values, first index %zu\n",name,bad,first);
    return bad==0;
}

static int validation_result(const char *name, const char *kind, int rc)
{
    if(rc==DB_VALIDATE_GOOD) return 1;
    fprintf(stderr,"FAIL %s: %s validation returned %d\n",name,kind,rc);
    return 0;
}

#define GET(T, G, F) do { T *p = G(db,name); ok = p != NULL; if(p) F(p); } while(0)

enum kind { K_curve, K_multimesh, K_multimeshadj, K_multivar, K_multimat, K_multimatspecies, K_csgmesh, K_csgvar, K_defvars, K_qmesh, K_qvar, K_ucdmesh, K_ucdvar, K_ptmesh, K_ptvar, K_mat, K_matspecies, K_var, K_obj, K_array, K_mrgtree, K_groupelmap, K_mrgvar, K_dir };

static int read_object(DBfile *db, const char *name, enum kind k)
{
    int ok = 0;
    switch(k) {
    case K_curve: GET(DBcurve, DBGetCurve, DBFreeCurve); break;
    case K_multimesh: GET(DBmultimesh, DBGetMultimesh, DBFreeMultimesh); break;
    case K_multimeshadj: {
        DBmultimeshadj *p = DBGetMultimeshadj(db,name,0,NULL);
        ok = p != NULL; if(p) DBFreeMultimeshadj(p); break;
    }
    case K_multivar: GET(DBmultivar, DBGetMultivar, DBFreeMultivar); break;
    case K_multimat: GET(DBmultimat, DBGetMultimat, DBFreeMultimat); break;
    case K_multimatspecies: GET(DBmultimatspecies, DBGetMultimatspecies, DBFreeMultimatspecies); break;
    case K_csgmesh: GET(DBcsgmesh, DBGetCsgmesh, DBFreeCsgmesh); break;
    case K_csgvar: GET(DBcsgvar, DBGetCsgvar, DBFreeCsgvar); break;
    case K_defvars: GET(DBdefvars, DBGetDefvars, DBFreeDefvars); break;
    case K_qmesh: GET(DBquadmesh, DBGetQuadmesh, DBFreeQuadmesh); break;
    case K_qvar: GET(DBquadvar, DBGetQuadvar, DBFreeQuadvar); break;
    case K_ucdmesh: {
        DBucdmesh *p=DBGetUcdmesh(db,name);
        ok=p!=NULL;
        if(p) {
            if(validate_objects) {
                if(p->zones) ok &= validation_result(name,"zonelist",
                    DBValidateZonelist(p->zones,p->nnodes>0?p->nnodes-1+p->zones->origin:-1));
                if(p->faces) ok &= validation_result(name,"facelist",
                    DBValidateFacelist(p->faces,p->nnodes>0?p->nnodes-1+p->faces->origin:-1));
            }
            DBFreeUcdmesh(p);
        }
        break;
    }
    case K_ucdvar: GET(DBucdvar, DBGetUcdvar, DBFreeUcdvar); break;
    case K_ptmesh: GET(DBpointmesh, DBGetPointmesh, DBFreePointmesh); break;
    case K_ptvar: GET(DBmeshvar, DBGetPointvar, DBFreePointvar); break;
    case K_mat: {
        DBmaterial *p=DBGetMaterial(db,name);
        ok=p!=NULL;
        if(p) {
            if(validate_objects) ok=validation_result(name,"material",DBValidateMaterial(p));
            DBFreeMaterial(p);
        }
        break;
    }
    case K_matspecies: GET(DBmatspecies, DBGetMatspecies, DBFreeMatspecies); break;
    case K_var: {
        void *p=DBGetVar(db,name);
        ok=p!=NULL;
        if(p) { if(scan_arrays) ok=scan_var(db,name,p); free(p); }
        break;
    }
    case K_obj:
        switch(DBInqVarType(db,name)) {
        case DB_FACELIST: {
            DBfacelist *p=DBGetFacelist(db,name);
            ok=p!=NULL;
            if(p) {
                if(validate_objects) ok=validation_result(name,"facelist",DBValidateFacelist(p,-1));
                DBFreeFacelist(p);
            }
            break;
        }
        case DB_ZONELIST: {
            DBzonelist *p=DBGetZonelist(db,name);
            ok=p!=NULL;
            if(p) {
                if(validate_objects) ok=validation_result(name,"zonelist",DBValidateZonelist(p,-1));
                DBFreeZonelist(p);
            }
            break;
        }
        case DB_PHZONELIST: GET(DBphzonelist, DBGetPHZonelist, DBFreePHZonelist); break;
        case DB_CSGZONELIST: GET(DBcsgzonelist, DBGetCSGZonelist, DBFreeCSGZonelist); break;
        case DB_INVALID_OBJECT: break;
        default: GET(DBobject, DBGetObject, DBFreeObject); break;
        }
        break;
    case K_array: GET(DBcompoundarray, DBGetCompoundarray, DBFreeCompoundarray); break;
    case K_mrgtree: GET(DBmrgtree, DBGetMrgtree, DBFreeMrgtree); break;
    case K_groupelmap: GET(DBgroupelmap, DBGetGroupelmap, DBFreeGroupelmap); break;
    case K_mrgvar: GET(DBmrgvar, DBGetMrgvar, DBFreeMrgvar); break;
    case K_dir: break;
    }
    return ok;
}
#undef GET

struct entry { char *name; enum kind kind; int link; };

static void walk(DBfile *db, const char *dir)
{
    DBtoc *toc;
    struct entry *entries;
    size_t n = 0, j;
    int i, q;
    unsigned long before = errors;
    if (DBSetDir(db,dir)<0 || errors != before) {
        fprintf(stderr,"FAIL directory %s\n",dir); ++failed; return;
    }
    before = errors;
    toc = DBGetToc(db);
    if (!toc || errors != before) {
        fprintf(stderr,"FAIL TOC %s\n",dir); ++failed; return;
    }
#define C(field,K) n += toc->n##field;
#define FIELDS(X) \
    X(curve,K_curve) \
    X(multimesh,K_multimesh) \
    X(multimeshadj,K_multimeshadj) \
    X(multivar,K_multivar) \
    X(multimat,K_multimat) \
    X(multimatspecies,K_multimatspecies) \
    X(csgmesh,K_csgmesh) \
    X(csgvar,K_csgvar) \
    X(defvars,K_defvars) \
    X(qmesh,K_qmesh) \
    X(qvar,K_qvar) \
    X(ucdmesh,K_ucdmesh) \
    X(ucdvar,K_ucdvar) \
    X(ptmesh,K_ptmesh) \
    X(ptvar,K_ptvar) \
    X(mat,K_mat) \
    X(matspecies,K_matspecies) \
    X(var,K_var) \
    X(obj,K_obj) \
    X(array,K_array) \
    X(mrgtree,K_mrgtree) \
    X(groupelmap,K_groupelmap) \
    X(mrgvar,K_mrgvar) \
    X(dir,K_dir)
    FIELDS(C)
#undef C
    entries = allocate(n*sizeof(*entries));
    j = 0;
    /* Snapshot all names before any further Silo calls. */
#define C(field,K) \
    for(i=0;i<toc->n##field;++i) { \
        entries[j].name = copy_string(toc->field##_names[i]); \
        entries[j].kind = K; entries[j].link = 0; \
        for(q=0;q<toc->nsymlink;++q) \
            if(!strcmp(entries[j].name,toc->symlink_names[q])) entries[j].link=1; \
        ++j; \
    }
    FIELDS(C)
#undef C
#undef FIELDS
    for(j=0;j<n;++j) {
        char *path = join(dir,entries[j].name);
        if(entries[j].kind == K_dir) {
            if(entries[j].link || !strcmp(entries[j].name,".") || !strcmp(entries[j].name,"..")) {
                printf("SKIP directory link %s\n",path); ++skipped;
            } else walk(db,path);
        } else {
            int ok;
            printf("READ %s\n",path); fflush(stdout);
            before = errors;
            ok = DBSetDir(db,dir)>=0 && errors==before;
            if(ok) ok = read_object(db,entries[j].name,entries[j].kind);
            if(!ok || errors!=before) { fprintf(stderr,"FAIL %s\n",path); ++failed; }
            else ++passed;
        }
        free(path); free(entries[j].name);
    }
    free(entries);
}

int main(int argc, char **argv)
{
    DBfile *db;
    unsigned long before;
    const char *filename=NULL;
    int i;
    for(i=1;i<argc;++i) {
        if(!strcmp(argv[i],"--scan")) scan_arrays=1;
        else if(!strcmp(argv[i],"--validate")) validate_objects=1;
        else if(!strcmp(argv[i],"--help") || !strcmp(argv[i],"-h")) {
            printf("Usage: %s [--scan] [--validate] file.silo\n",argv[0]);
            return 0;
        } else if(argv[i][0]!='-' && !filename) filename=argv[i];
        else { fprintf(stderr,"Unexpected argument: %s\n",argv[i]); return 2; }
    }
    if(!filename) { fprintf(stderr,"Usage: %s [--scan] [--validate] file.silo\n",argv[0]); return 2; }
    DBShowErrors(DB_ALL,on_error);
    DBSetDataReadMask2(DBAll);
    db = DBOpen(filename,DB_UNKNOWN,DB_READ);
    if(!db) return 2;
    if(errors) ++failed;
    walk(db,"/");
    if(scan_arrays && DBGetDriverType(db)==DB_HDF5 &&
       !DBGuessHasFriendlyHDF5Names(db))
        walk(db,"/.silo");
    before = errors;
    if(DBClose(db)<0 || errors!=before) ++failed;
    printf("Passed: %lu  Failed: %lu  Skipped: %lu  Error callbacks: %lu\n",passed,failed,skipped,errors);
    printf("Arrays scanned: %lu  Datatype warnings: %lu\n",scanned,warnings);
    return failed ? 1 : 0;
}
