#ifndef SPARSEMAT_H
#define SPARSEMAT_H

#include "alloc.h"

//ldoc on
/**
 * # `sparsemat.h`: Sparse matrices in COO or CSR format
 *
 * A `sparsemat_t` wraps a sparse matrix that is stored in one of two
 * formats, and it moves from the first to the second at most once.
 *
 * 1. **Assembly (COO).**  A new matrix is stored in coordinate (COO)
 *    format.  Entries may be added at any position, and the set of
 *    positions added so far forms the matrix's sparsity pattern (its
 *    "graph").
 * 2. **Fixed graph (CSR).**  The first operation that reads the matrix
 *    (getting an entry, multiplication, norm) converts it to compressed
 *    sparse row (CSR) format, summing duplicate entries.  This fixes the
 *    graph.  Entries can still be added to or cleared, but only at
 *    positions already in the graph.
 *
 * The table shows what each function does in each format.
 * "Converts" means that, on a COO matrix, the function first converts it
 * to CSR and then works on the CSR matrix.
 *
 * | Function           | COO (graph not fixed)          | CSR (graph fixed)                  |
 * |--------------------|--------------------------------|------------------------------------|
 * | `sparsemat_malloc` | creates an empty COO matrix    | n/a                                |
 * | `sparsemat_free`   | frees the matrix               | frees the matrix                   |
 * | `sparsemat_clear`  | zeroes all stored values       | zeroes all stored values           |
 * | `sparsemat_addto`  | appends `(i,j,x)`, any `(i,j)` | adds `x`; `(i,j)` must be in graph |
 * | `sparsemat_get`    | converts                       | returns entry `(i,j)`              |
 * | `sparsemat_mvmult` | converts                       | computes `y = A*x`                 |
 * | `sparsemat_norm2`  | converts                       | squared Frobenius norm             |
 *
 * Clients should not access the fields directly; use the functions below.
 */

struct coo_matrix;
struct csr_matrix;

typedef struct sparsemat_t {
    int graph_fixed;                // 0: coo, 1: csr
    union {
        struct coo_matrix *coo;     // live iff !graph_fixed
        struct csr_matrix *csr;     // live iff graph_fixed
    } u;
} *sparsemat_t;

// Create an empty m-by-n matrix with room for up to maxn additions
// before the graph is fixed
sparsemat_t sparsemat_malloc(int m, int n, int maxn);
void sparsemat_free(sparsemat_t sm);

// Set all entries to zero, keeping the graph
void sparsemat_clear(sparsemat_t sm);

// Fix the graph (no-op if already fixed)
// void sparsemat_fix_graph(sparsemat_t sm);

// Get entry (i,j), fixing the graph first; 0 if (i,j) is not in the graph
double sparsemat_get(sparsemat_t sm, int i, int j);

// Add x to entry (i,j).  Before the graph is fixed, (i,j) joins the graph
// (even if x is zero).  After, (i,j) must already be in the graph.
void sparsemat_addto(sparsemat_t sm, int i, int j, double x);

// Compute y = A*x, fixing the graph first
void sparsemat_mvmult(sparsemat_t sm, double *x, double *y);

// Squared Frobenius norm, fixing the graph first
double sparsemat_norm2(sparsemat_t sm);



//ldoc off
#endif /* SPARSEMAT_H */
