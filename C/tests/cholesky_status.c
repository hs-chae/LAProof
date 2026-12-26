#include <fenv.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "densemat.h"

/* Each invocation owns a fresh input; solve may terminate the process. */
int main(int argc, char **argv) {
    if (argc < 3 || fegetround() != FE_TONEAREST) return 2;
    const int n = atoi(argv[2]);
    if (n < 1 || n > 1075) return 2;
    double *a = calloc((size_t)n*n, sizeof *a);
    double *b = calloc((size_t)n, sizeof *b);
    if (!a || !b) return 3;
    for (int j=0; j<n; ++j) { a[j+j*n]=1.0; b[j]=1.0; }
    const int spd = strstr(argv[1], "spd") != NULL;
    if (spd) {
        if (n != 2) return 2;
        a[0]=4.0; a[1]=2.0; a[2]=2.0; a[3]=10.0;
        b[0]=6.0; b[1]=12.0;
    }
    if (argv[1][0]=='s') {
        densematn_cfactor_and_solve(a,b,n);
        int differences=0;
        for (int i=0; i<n; ++i) differences += b[i]!=1.0;
        printf("solve n=%d solution_differences=%d\n",n,differences);
        free(a);free(b);
        return differences != 0;
    }
    if (argc > 3) {
        double pivot;
        switch (argv[3][0]) {
        case 'z': pivot=0.0;break;
        case 'm': pivot=-0.0;break;
        case 'n': pivot=NAN;break;
        case 'i': pivot=INFINITY;break;
        case 'b': pivot=-1.0;break;
        default: return 2;
        }
        a[(n-1)+(n-1)*n]=pivot;
        if (argc > 4) a[0]=0.0;
    }
    const int status=densematn_cfactor(a,n);
    int differences=0;
    for (int j=0;j<n;++j)
        for(int i=0;i<=j;++i) {
            const double expected=spd ? (i==j ? (i==0 ? 2.0 : 3.0) : 1.0) : (double)(i==j);
            differences += a[i+j*n]!=expected;
        }
    printf("factor n=%d status=%d upper_triangle_differences=%d\n",n,status,differences);
    free(a);free(b);
    return 0;
}
