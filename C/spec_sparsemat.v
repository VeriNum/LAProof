(**  * LAProof.C.spec_sparsemat: VST specifications of functions on two-phase sparse matrices. *)
(** ** Corresponds to C program [sparsemat.h] and [sparsemat.c] *)
Require Import VST.floyd.proofauto.
From VSTlib Require Import spec_malloc.
From LAProof.C Require Import sparsemat floatlib sparse_model spec_alloc spec_sparse.
From vcfloat Require Import FPStdCompCert FPStdLib.

Set Bullet Behavior "Strict Subproofs".

Open Scope logic.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

Definition t_sparsemat := Tstruct _sparsemat_t noattr.

(** ** The COO phase (graph not yet fixed) *)

(** [sparsemat_coo sh coo p]: [p] is a [sparsemat_t] whose graph is not yet fixed,
  holding the triples of [coo].  The value at [(i,j)] is any sum ([sum_any]) of the
  triples at [(i,j)], and the graph is the set of their positions.
  The capacity is hidden, as in [spec_sparse.coo_rep]; [add_to_coo_matrix]
  exits when it is exceeded.
  The header is a single [data_at] of the whole struct, so it owns the padding
  that [free] needs; [inl q] ([inr q]) is the union's [coo] ([csr]) member. *)
Definition sparsemat_coo (sh: share) (coo: coo_matrix Tdouble) (p: val) : mpred :=
  EX (q: val) (maxn: Z) (rp cp vp: val),
    data_at sh t_sparsemat (Vint (Int.repr 0), inl q) p *
    malloc_token sh t_sparsemat p *
    coo_rep' sh coo maxn rp cp vp q *
    coo_tokens sh maxn rp cp vp q.

(** ** The CSR phase (graph fixed) *)

(** [sparsemat_csr sh csr p]: [p] is a [sparsemat_t] whose graph is fixed,
  holding the CSR matrix [csr].  The graph is the set of positions
  [(i, Znth k (csr_col_ind csr))] for [k] in row [i]; [csr_matrix_wellformed]
  makes the column indices in each row strictly increasing, as [csr_find] needs.
  The number of stored entries fits in an [int], as [double_clear] needs; this holds
  after [sparsemat_fix_graph], since it is at most the COO capacity.
  The dimensions have the same bounds as in [spec_sparse.coo_rep], so that
  [i+1] cannot overflow in [sparsemat_get]. *)
Definition sparsemat_csr (sh: share) (csr: csr_matrix Tdouble) (p: val) : mpred :=
  EX (q: val) (v ci rp: val),
    !! (csr_matrix_wellformed csr /\ Zlength (csr_vals csr) <= Int.max_signed
        /\ csr_rows csr < Int.max_signed /\ csr_cols csr < Int.max_signed) &&
    data_at sh t_sparsemat (Vint (Int.repr 1), inr q) p *
    malloc_token sh t_sparsemat p *
    csr_rep' sh csr v ci rp q *
    csr_tokens sh csr v ci rp q.

(** ** Either phase *)

(** A [sparsemat] is [inl coo] before the graph is fixed, [inr csr] after. *)
Definition sparsemat := (coo_matrix Tdouble + csr_matrix Tdouble)%type.

Definition sparsemat_rep (sh: share) (s: sparsemat) (p: val) : mpred :=
  match s with
  | inl coo => sparsemat_coo sh coo p
  | inr csr => sparsemat_csr sh csr p
  end.

(** [sparsemat_zero s] sets every stored value to zero, keeping the positions
  (and, before the graph is fixed, the duplicate triples). *)
Definition coo_zero (coo: coo_matrix Tdouble) : coo_matrix Tdouble :=
  Build_coo_matrix _ (coo_rows coo) (coo_cols coo)
    (map (fun e => (fst e, Zconst Tdouble 0)) (coo_entries coo)).

Definition csr_zero (csr: csr_matrix Tdouble) : csr_matrix Tdouble :=
  Build_csr_matrix _ (csr_cols csr)
    (Zrepeat (Zconst Tdouble 0) (Zlength (csr_vals csr)))
    (csr_col_ind csr) (csr_row_ptr csr).

Definition sparsemat_zero (s: sparsemat) : sparsemat :=
  match s with
  | inl coo => inl (coo_zero coo)
  | inr csr => inr (csr_zero csr)
  end.

Definition sparsemat_rows (s: sparsemat) : Z :=
  match s with inl coo => coo_rows coo | inr csr => csr_rows csr end.

Definition sparsemat_cols (s: sparsemat) : Z :=
  match s with inl coo => coo_cols coo | inr csr => csr_cols csr end.

(** The graph, using [spec_sparse.coo_graph] and [spec_sparse.csr_graph]. *)
Definition sparsemat_graph (s: sparsemat) (i j: Z) : Prop :=
  match s with inl coo => coo_graph coo i j | inr csr => csr_graph csr i j end.

(** [sparsemat_to_matrix s m]: [s] represents the dense matrix [m].
  Before the graph is fixed, [m] is not unique, since the duplicates at a
  position may be summed in any order. *)
Definition sparsemat_to_matrix (s: sparsemat) (m: matrix Tdouble) : Prop :=
  match s with inl coo => coo_to_matrix coo m | inr csr => csr_to_matrix csr m end.

(** [sparsemat_fixed s csr]: [csr] is what fixing the graph of [s] gives.
  From a COO matrix, it has the same shape and graph, and represents one of
  the matrices that the COO matrix represents.  From a CSR matrix, it is unchanged. *)
Definition sparsemat_fixed (s: sparsemat) (csr: csr_matrix Tdouble) : Prop :=
  match s with
  | inl coo =>
      coo_rows coo = csr_rows csr /\ coo_cols coo = csr_cols csr /\
      (forall i j, coo_graph coo i j <-> csr_graph csr i j) /\
      exists m, coo_to_matrix coo m /\ csr_to_matrix csr m
  | inr csr' => csr = csr'
  end.

(** [sparsemat_addto_rel s i j x s']: adding [x] at [(i,j)] turns [s] into [s'].
  Before the graph is fixed, the triple [(i,j,x)] is appended.  After, [x] is
  added to the value at the position [k] that [csr_find] finds. *)
Definition sparsemat_addto_rel (s: sparsemat) (i j: Z) (x: ftype Tdouble) (s': sparsemat) : Prop :=
  match s with
  | inl coo => s' = inl (add_to_coo coo i j x)
  | inr csr => exists k, csr_find_result csr i j k /\ s' = inr (csr_add_at csr i k x)
  end.

(** ** Memory management *)

Definition sparsemat_malloc_spec :=
  DECLARE _sparsemat_malloc
  WITH m: Z, n: Z, maxn: Z, gv: globals
  PRE [ tint, tint, tint ]
    PROP(0 <= m < Int.max_signed;
         0 <= n < Int.max_signed;
         0 <= maxn <= Int.max_signed)
    PARAMS (Vint (Int.repr m); Vint (Int.repr n); Vint (Int.repr maxn)) GLOBALS (gv)
    SEP( mem_mgr gv )
  POST [ tptr t_sparsemat ]
   EX p: val,
    PROP ()
    RETURN (p)
    SEP(sparsemat_coo Ews (Build_coo_matrix _ m n nil) p; mem_mgr gv).

(** [sparsemat_free] works in either phase. *)
Definition sparsemat_free_spec :=
  DECLARE _sparsemat_free
  WITH s: sparsemat, p: val, gv: globals
  PRE [ tptr t_sparsemat ]
    PROP ()
    PARAMS (p) GLOBALS (gv)
    SEP(sparsemat_rep Ews s p; mem_mgr gv)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP(mem_mgr gv).

(** ** Clearing *)

Definition sparsemat_clear_spec :=
  DECLARE _sparsemat_clear
  WITH sh: share, s: sparsemat, p: val
  PRE [ tptr t_sparsemat ]
    PROP (writable_share sh)
    PARAMS (p)
    SEP(sparsemat_rep sh s p)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP(sparsemat_rep sh (sparsemat_zero s) p).

(** ** Fixing the graph *)

Definition sparsemat_fix_graph_spec :=
  DECLARE _sparsemat_fix_graph
  WITH s: sparsemat, p: val, gv: globals
  PRE [ tptr t_sparsemat ]
    PROP ()
    PARAMS (p) GLOBALS (gv)
    SEP(sparsemat_rep Ews s p; mem_mgr gv)
  POST [ tvoid ]
   EX csr: csr_matrix Tdouble,
    PROP (sparsemat_fixed s csr)
    RETURN ()
    SEP(sparsemat_csr Ews csr p; mem_mgr gv).

(** ** Getting entries *)

(** [sparsemat_get] fixes the graph, so it has [fix_graph]'s footprint.
  The result is entry [(i,j)] of the matrix that the fixed [csr] represents
  (zero off the graph). *)
Definition sparsemat_get_spec :=
  DECLARE _sparsemat_get
  WITH s: sparsemat, p: val, i: Z, j: Z, gv: globals
  PRE [ tptr t_sparsemat, tint, tint ]
    PROP (0 <= i < sparsemat_rows s; 0 <= j < sparsemat_cols s)
    PARAMS (p; Vint (Int.repr i); Vint (Int.repr j)) GLOBALS (gv)
    SEP(sparsemat_rep Ews s p; mem_mgr gv)
  POST [ tdouble ]
   EX (csr: csr_matrix Tdouble) (m: matrix Tdouble),
    PROP (sparsemat_fixed s csr; csr_to_matrix csr m)
    RETURN (Vfloat (matrix_index m (Z.to_nat i) (Z.to_nat j)))
    SEP(sparsemat_csr Ews csr p; mem_mgr gv).

(** ** Adding to entries *)

(** After the graph is fixed, [(i,j)] must be in the graph, as [sparsemat.h] says
  (the C code does nothing otherwise, but clients should not rely on that). *)
Definition sparsemat_addto_spec :=
  DECLARE _sparsemat_addto
  WITH sh: share, s: sparsemat, p: val, i: Z, j: Z, x: ftype Tdouble
  PRE [ tptr t_sparsemat, tint, tint, tdouble ]
    PROP (writable_share sh;
          0 <= i < sparsemat_rows s; 0 <= j < sparsemat_cols s;
          match s with inl _ => True | inr csr => csr_graph csr i j end)
    PARAMS (p; Vint (Int.repr i); Vint (Int.repr j); Vfloat x)
    SEP(sparsemat_rep sh s p)
  POST [ tvoid ]
   EX s': sparsemat,
    PROP (sparsemat_addto_rel s i j x s')
    RETURN ()
    SEP(sparsemat_rep sh s' p).

(** ** Matrix-vector multiplication *)

(** [sparsemat_mvmult] fixes the graph, then computes [y = s*x].
  As in [spec_sparse.csr_matrix_vector_multiply_spec], the result is accurate
  only for finite inputs; before the graph is fixed, that means every matrix that
  [s] may represent is finite. *)
Definition sparsemat_mvmult_spec :=
  DECLARE _sparsemat_mvmult
  WITH s: sparsemat, p: val, shx: share, shy: share,
       xv: vector Tdouble, x: val, y: val, gv: globals
  PRE [ tptr t_sparsemat, tptr tdouble, tptr tdouble ]
    PROP (readable_share shx; writable_share shy;
          Zlength xv = sparsemat_cols s;
          Forall finite xv;
          forall m, sparsemat_to_matrix s m -> Forall (Forall finite) m)
    PARAMS (p; x; y) GLOBALS (gv)
    SEP(sparsemat_rep Ews s p; mem_mgr gv;
        data_at shx (tarray tdouble (Zlength xv)) (map Vfloat xv) x;
        data_at_ shy (tarray tdouble (sparsemat_rows s)) y)
  POST [ tvoid ]
   EX (csr: csr_matrix Tdouble) (m: matrix Tdouble) (yv: vector Tdouble),
    PROP (sparsemat_fixed s csr; csr_to_matrix csr m;
          Forall2 feq yv (matrix_vector_mult m xv))
    RETURN ()
    SEP(sparsemat_csr Ews csr p; mem_mgr gv;
        data_at shx (tarray tdouble (Zlength xv)) (map Vfloat xv) x;
        data_at shy (tarray tdouble (sparsemat_rows s)) (map Vfloat yv) y).

(** ** Norm *)

(** [sparsemat_norm2] fixes the graph, then returns the squared Frobenius norm
  of the fixed [csr] (see [spec_sparse.csr_frobenius_norm2]).  Since
  [csr_frobenius_norm2] assumes finiteness itself, no finiteness precondition is needed. *)
Definition sparsemat_norm2_spec :=
  DECLARE _sparsemat_norm2
  WITH s: sparsemat, p: val, gv: globals
  PRE [ tptr t_sparsemat ]
    PROP ()
    PARAMS (p) GLOBALS (gv)
    SEP(sparsemat_rep Ews s p; mem_mgr gv)
  POST [ tdouble ]
   EX (csr: csr_matrix Tdouble) (r: ftype Tdouble),
    PROP (sparsemat_fixed s csr; csr_frobenius_norm2 csr r)
    RETURN (Vfloat r)
    SEP(sparsemat_csr Ews csr p; mem_mgr gv).

(** ** Interface *)

(** The functions called from [sparsemat.c]: [free] (a subset of [MallocASI]),
  the [alloc] wrappers, and the [sparse] module. *)
Definition sparsemat_imports : funspecs :=
  [ free_spec' ] ++
  [ spec_alloc.surely_malloc_spec'; spec_alloc.double_clear_spec ] ++
  [ create_coo_matrix_spec; add_to_coo_matrix_spec; coo_to_csr_matrix_spec;
    csr_find_spec; add_to_csr_matrix_spec; csr_matrix_vector_multiply_spec;
    csr_matrix_norm2_spec ].

Definition SparsematASI : funspecs :=
  [ sparsemat_malloc_spec; sparsemat_free_spec; sparsemat_clear_spec;
    sparsemat_fix_graph_spec; sparsemat_get_spec; sparsemat_addto_spec;
    sparsemat_mvmult_spec; sparsemat_norm2_spec ].

Definition Gprog : funspecs := sparsemat_imports ++ SparsematASI.
