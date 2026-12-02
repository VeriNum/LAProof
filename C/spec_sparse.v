Require Import VST.floyd.proofauto.
From VSTlib Require Import spec_malloc.
From LAProof.C Require Import floatlib sparse sparse_model distinct spec_alloc.
From LAProof.C Require spec_densemat. 
From vcfloat Require Import FPStdCompCert FPStdLib.
Require Import VSTlib.spec_math.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

Set Bullet Behavior "Strict Subproofs".

Open Scope logic.

Definition t_csr := Tstruct _csr_matrix noattr.
Definition t_coo := Tstruct _coo_matrix noattr.

Definition csr_rep' sh (csr: csr_matrix Tdouble) (v: val) (ci: val) (rp: val) (p: val) :=
  data_at sh t_csr (v,(ci,(rp,(Vint (Int.repr (csr_rows csr)), Vint (Int.repr (csr_cols csr)))))) p *
  data_at sh (tarray tdouble (Zlength (csr_col_ind csr))) (map Vfloat (csr_vals csr)) v * 
  data_at sh (tarray tuint (Zlength (csr_col_ind csr))) (map Vint (map Int.repr (csr_col_ind csr))) ci *
  data_at sh (tarray tuint (csr_rows csr + 1)) (map Vint (map Int.repr (csr_row_ptr csr))) rp.

Definition csr_rep (sh: share) (csr: csr_matrix Tdouble) (p: val) : mpred :=
  EX v: val, EX ci: val, EX rp: val,
  csr_rep' sh csr v ci rp p.

Definition csr_token' (csr: csr_matrix Tdouble) (p: val) : mpred :=
 EX v: val, EX ci: val, EX rp: val,
    csr_rep' Ews csr v ci rp p -*
    (csr_rep' Ews csr v ci rp p
     * (spec_malloc.malloc_token Ews t_csr p *
        spec_malloc.malloc_token Ews (tarray tdouble (Zlength (csr_vals csr))) v *
        spec_malloc.malloc_token Ews (tarray tuint (Zlength (csr_vals csr))) ci *
        spec_malloc.malloc_token Ews (tarray tuint (csr_rows csr + 1)) rp)).

Definition csr_token (m: matrix Tdouble) (p: val) : mpred :=
 EX (csr: csr_matrix Tdouble) (H: csr_to_matrix csr m), csr_token' csr p.

Definition coo_rep (sh: share) (coo: coo_matrix Tdouble) (p: val) : mpred :=
 EX (maxn: Z) (rp cp vp : val), 
 !! (0 <= Zlength (coo_entries coo) <= maxn /\ maxn <= Int.max_signed 
     /\ 0 <= coo_rows coo < Int.max_signed 
     /\ 0 <= coo_cols coo < Int.max_signed /\ coo_matrix_wellformed coo) &&
  data_at sh t_coo (rp, (cp, (vp, (Vint (Int.repr (Zlength (coo_entries coo))), (Vint (Int.repr maxn), 
                     (Vint (Int.repr (coo_rows coo)), 
                     (Vint (Int.repr (coo_cols coo))))))))) p *
  data_at sh (tarray tuint maxn)
    (map (fun e => Vint (Int.repr (fst (fst e)))) (coo_entries coo) 
     ++ Zrepeat Vundef (maxn-(Zlength (coo_entries coo)))) rp *
  data_at sh (tarray tuint maxn)
    (map (fun e => Vint (Int.repr (snd (fst e)))) (coo_entries coo) 
     ++ Zrepeat Vundef (maxn-(Zlength (coo_entries coo)))) cp *
  data_at sh (tarray tdouble maxn)
    (map (fun e => Vfloat (snd e)) (coo_entries coo) 
     ++ Zrepeat Vundef (maxn-(Zlength (coo_entries coo)))) vp.

(** [coo_rep'] is the body of [coo_rep] with the capacity and array
  pointers exposed, so that [coo_tokens] can refer to them. *)
Definition coo_rep' (sh: share) (coo: coo_matrix Tdouble) (maxn: Z) (rp cp vp: val) (p: val) : mpred :=
 !! (0 <= Zlength (coo_entries coo) <= maxn /\ maxn <= Int.max_signed
     /\ 0 <= coo_rows coo < Int.max_signed
     /\ 0 <= coo_cols coo < Int.max_signed /\ coo_matrix_wellformed coo) &&
  data_at sh t_coo (rp, (cp, (vp, (Vint (Int.repr (Zlength (coo_entries coo))), (Vint (Int.repr maxn),
                     (Vint (Int.repr (coo_rows coo)),
                     (Vint (Int.repr (coo_cols coo))))))))) p *
  data_at sh (tarray tuint maxn)
    (map (fun e => Vint (Int.repr (fst (fst e)))) (coo_entries coo)
     ++ Zrepeat Vundef (maxn-(Zlength (coo_entries coo)))) rp *
  data_at sh (tarray tuint maxn)
    (map (fun e => Vint (Int.repr (snd (fst e)))) (coo_entries coo)
     ++ Zrepeat Vundef (maxn-(Zlength (coo_entries coo)))) cp *
  data_at sh (tarray tdouble maxn)
    (map (fun e => Vfloat (snd e)) (coo_entries coo)
     ++ Zrepeat Vundef (maxn-(Zlength (coo_entries coo)))) vp.

Lemma coo_rep_eq: forall sh coo p,
  coo_rep sh coo p = EX (maxn: Z) (rp cp vp: val), coo_rep' sh coo maxn rp cp vp p.
Proof. reflexivity. Qed.

(** The malloc tokens of a COO matrix depend only on its capacity, not its contents,
  so they survive [add_to_coo_matrix] and sorting. *)
Definition coo_tokens (sh: share) (maxn: Z) (rp cp vp: val) (p: val) : mpred :=
  spec_malloc.malloc_token sh t_coo p *
  spec_malloc.malloc_token sh (tarray tuint maxn) rp *
  spec_malloc.malloc_token sh (tarray tuint maxn) cp *
  spec_malloc.malloc_token sh (tarray tdouble maxn) vp.

(** Like [coo_tokens], the malloc tokens of a CSR matrix depend only on its shape
  (number of stored entries and rows), unlike [csr_token],
  so they survive changes to the stored values.
  The array types match those in [csr_rep']. *)
Definition csr_tokens (sh: share) (csr: csr_matrix Tdouble) (v ci rp: val) (p: val) : mpred :=
  spec_malloc.malloc_token sh t_csr p *
  spec_malloc.malloc_token sh (tarray tdouble (Zlength (csr_col_ind csr))) v *
  spec_malloc.malloc_token sh (tarray tuint (Zlength (csr_col_ind csr))) ci *
  spec_malloc.malloc_token sh (tarray tuint (csr_rows csr + 1)) rp.

(** The sparsity pattern ("graph"): [(i,j)] is the position of some triple (COO),
  or a stored position of row [i] (CSR). *)
Definition coo_graph {t} (coo: coo_matrix t) (i j: Z) : Prop :=
  In (i,j) (map fst (coo_entries coo)).

Definition csr_graph {t} (csr: csr_matrix t) (i j: Z) : Prop :=
  0 <= i < csr_rows csr /\
  exists k, Znth i (csr_row_ptr csr) <= k < Znth (i+1) (csr_row_ptr csr)
            /\ Znth k (csr_col_ind csr) = j.

(** [coo_to_csr_matrix] sorts [coo] in place (giving [coo'], with the same
  capacity and arrays) and returns a fresh CSR matrix with the same graph,
  representing one of the matrices that [coo] represents.
  The CSR matrix comes with its own malloc tokens, so it can be freed. *)
Definition coo_to_csr_matrix_spec :=
 DECLARE _coo_to_csr_matrix
 WITH sh: share, coo: coo_matrix Tdouble, p: val, maxn: Z, rp: val, cp: val, vp: val, gv: globals
 PRE [ tptr t_coo ]
    PROP(writable_share sh;
         coo_matrix_wellformed coo)
    PARAMS( p )
    GLOBALS (gv)
    SEP (coo_rep' sh coo maxn rp cp vp p; mem_mgr gv)
 POST [ tptr t_csr ]
   EX coo': coo_matrix Tdouble, EX csr: csr_matrix Tdouble, EX m: matrix Tdouble,
   EX q: val, EX v: val, EX ci: val, EX rp': val,
    PROP(coo_matrix_equiv coo coo'; coo_to_matrix coo m; csr_to_matrix csr m;
         csr_matrix_wellformed csr;
         coo_cols coo = csr_cols csr;
         Zlength (csr_vals csr) <= Zlength (coo_entries coo);
         forall i j, coo_graph coo i j <-> csr_graph csr i j)
    RETURN( q )
    SEP (coo_rep' sh coo' maxn rp cp vp p;
         csr_rep' Ews csr v ci rp' q; csr_tokens Ews csr v ci rp' q; mem_mgr gv).

Definition csr_matrix_rows_spec :=
 DECLARE _csr_matrix_rows
 WITH sh: share, m: val, mval: matrix Tdouble, csr: csr_matrix Tdouble
 PRE [ tptr t_csr ]
    PROP (readable_share sh; matrix_rows mval < Int.max_unsigned; csr_to_matrix csr mval)
    PARAMS (m)
    SEP (csr_rep sh csr m)
 POST [ tuint ]
    PROP ()
    RETURN (Vint (Int.repr (matrix_rows mval)))
    SEP (csr_rep sh csr m).

Definition csr_row_vector_multiply_spec :=
 DECLARE _csr_row_vector_multiply
 WITH sh1: share, sh2: share, sh3: share,
      m: val, mval: matrix Tdouble, csr: csr_matrix Tdouble, 
      v: val, vval: vector Tdouble, i: Z
 PRE [ tptr t_csr, tptr tdouble, tuint ]
    PROP(readable_share sh1; readable_share sh2; writable_share sh3;
             csr_to_matrix csr mval;
             matrix_cols mval (Zlength vval);
             matrix_rows mval < Int.max_unsigned;
             Zlength vval < Int.max_unsigned;
             0 <= i < matrix_rows mval;
             Forall finite vval;
             Forall (Forall finite) mval)
    PARAMS(m; v; Vint (Int.repr i))
    SEP (csr_rep sh1 csr m;
         data_at sh2 (tarray tdouble (Zlength vval)) (map Vfloat vval) v)
 POST [ tdouble ]
   EX s: ftype Tdouble,
    PROP(feq s (dotprod (Znth i mval) vval)) 
    RETURN(Vfloat s)
    SEP (csr_rep sh1 csr m;
          data_at sh2 (tarray tdouble (Zlength vval)) (map Vfloat vval) v).

Definition csr_matrix_vector_multiply_byrows_spec :=
 DECLARE _csr_matrix_vector_multiply_byrows
 WITH sh1: share, sh2: share, sh3: share,
      m: val, mval: matrix Tdouble, csr: csr_matrix Tdouble, 
      v: val, vval: vector Tdouble, p: val
 PRE [ tptr t_csr, tptr tdouble, tptr tdouble ]
    PROP(readable_share sh1; readable_share sh2; writable_share sh3;
             csr_to_matrix csr mval;
             matrix_cols mval (Zlength vval);
             matrix_rows mval < Int.max_unsigned;
             Zlength vval < Int.max_unsigned;
             Forall finite vval;
             Forall (Forall finite) mval)
    PARAMS(m; v; p)
    SEP (csr_rep sh1 csr m;
         data_at sh2 (tarray tdouble (Zlength vval)) (map Vfloat vval) v; 
         data_at_ sh3 (tarray tdouble (matrix_rows mval)) p)
 POST [ tvoid ]
   EX result: vector Tdouble,
    PROP(Forall2 feq result (matrix_vector_mult mval vval)) 
    RETURN()
    SEP (csr_rep sh1 csr m;
          data_at sh2 (tarray tdouble (Zlength vval)) (map Vfloat vval) v; 
          data_at sh3 (tarray tdouble (matrix_rows mval)) 
             (map Vfloat result) p).

Definition csr_matrix_vector_multiply_spec :=
 DECLARE _csr_matrix_vector_multiply
 WITH sh1: share, sh2: share, sh3: share,
      m: val, mval: matrix Tdouble, csr: csr_matrix Tdouble,
      vp: val, ci: val, rp: val,
      v: val, vval: vector Tdouble, p: val
 PRE [ tptr t_csr, tptr tdouble, tptr tdouble ]
    PROP(readable_share sh1; readable_share sh2; writable_share sh3;
             csr_to_matrix csr mval;
             matrix_cols mval (Zlength vval);
             matrix_rows mval < Int.max_unsigned;
             Zlength vval < Int.max_unsigned;
             Forall finite vval;
             Forall (Forall finite) mval)
    PARAMS(m; v; p)
    SEP (csr_rep' sh1 csr vp ci rp m;
         data_at sh2 (tarray tdouble (Zlength vval)) (map Vfloat vval) v; 
         data_at_ sh3 (tarray tdouble (matrix_rows mval)) p)
 POST [ tvoid ]
   EX result: vector Tdouble,
    PROP(Forall2 feq result (matrix_vector_mult mval vval)) 
    RETURN()
    SEP (csr_rep' sh1 csr vp ci rp m;
          data_at sh2 (tarray tdouble (Zlength vval)) (map Vfloat vval) v; 
          data_at sh3 (tarray tdouble (matrix_rows mval)) 
             (map Vfloat result) p).

Definition add_to_coo {t} (coo: coo_matrix t) (i j: Z) (v: ftype t): coo_matrix t :=
 {| coo_rows := coo_rows coo ;
    coo_cols := coo_cols coo ;
    coo_entries := coo_entries coo ++ [(i,j,v)]
  |}.

Definition add_to_coo_matrix_spec :=
 DECLARE _add_to_coo_matrix
 WITH sh: share, p : val, maxn: Z, rp: val, cp: val, vp: val,
      i: Z, j: Z, x: ftype Tdouble, coo: coo_matrix Tdouble
 PRE [ tptr t_coo, tuint, tuint, tdouble ]
   PROP (writable_share sh; 0 <= i < coo_rows coo; 0 <= j < coo_cols coo) 
   PARAMS ( p; Vint (Int.repr i); Vint (Int.repr j); Vfloat x) 
   SEP (coo_rep' sh coo maxn rp cp vp p)
 POST [ tvoid ]
   PROP ()
   RETURN ()
   SEP (coo_rep' sh (add_to_coo coo i j x) maxn rp cp vp p).

Definition swap_spec :=
 DECLARE _swap
 WITH sh: share, coo: coo_matrix Tdouble, p: val, maxn: Z, rp: val, cp: val, vp: val, a: Z, b: Z
 PRE [ tptr t_coo, tuint, tuint ]
    PROP(writable_share sh;
         coo_matrix_wellformed coo;
         0 <= a < Zlength (coo_entries coo);
         0 <= b < Zlength (coo_entries coo))
    PARAMS( p; Vint (Int.repr a); Vint (Int.repr b))
    SEP (coo_rep' sh coo maxn rp cp vp p)
 POST [ tvoid ]
   EX coo': coo_matrix Tdouble,
    PROP(coo_rows coo' = coo_rows coo; 
         coo_cols coo' = coo_cols coo;
         coo_entries coo' = 
          upd_Znth a (upd_Znth b (coo_entries coo) 
                        (Znth a (coo_entries coo))) 
                 (Znth b (coo_entries coo)))
    RETURN( )
    SEP (coo_rep' sh coo' maxn rp cp vp p).

Definition coo_quicksort_spec :=
 DECLARE _coo_quicksort
 WITH sh: share, coo: coo_matrix Tdouble, p: val, maxn: Z, rp: val, cp: val, vp: val, base: Z, n: Z
 PRE [ tptr t_coo, tuint, tuint ]
    PROP(writable_share sh;
         coo_matrix_wellformed coo;
         0 <= base; base <= base+n <= Zlength (coo_entries coo))
    PARAMS( p; Vint (Int.repr base); Vint (Int.repr n))
    SEP (coo_rep' sh coo maxn rp cp vp p)
 POST [ tvoid ]
   EX coo': coo_matrix Tdouble,
    PROP(coo_matrix_equiv coo coo';
         sorted coord_le (sublist base (base+n) (coo_entries coo'));
         (* entries outside [base, base+n) are untouched; needed for the recursive calls *)
         sublist 0 base (coo_entries coo') = sublist 0 base (coo_entries coo);
         sublist (base+n) (Zlength (coo_entries coo)) (coo_entries coo') =
           sublist (base+n) (Zlength (coo_entries coo)) (coo_entries coo))
    RETURN( )
    SEP (coo_rep' sh coo' maxn rp cp vp p).

Definition coo_count_spec :=
 DECLARE _coo_count
 WITH sh: share, coo: coo_matrix Tdouble, p: val, maxn: Z, rp: val, cp: val, vp: val
 PRE [ tptr t_coo ]
    PROP(writable_share sh;
         coo_matrix_wellformed coo;
         sorted coord_le (coo_entries coo))
    PARAMS( p )
    SEP (coo_rep' sh coo maxn rp cp vp p)
 POST [ tuint ]
    PROP()
    RETURN( Vint (Int.repr (count_distinct (coo_entries coo))) )
    SEP (coo_rep' sh coo maxn rp cp vp p).


(* coo_less is the strict lexicographic order on coordinates, i.e. not (b <= a) *)
Definition coo_less_spec :=
 DECLARE _coo_less
 WITH sh: share, coo: coo_matrix Tdouble, p: val, maxn: Z, rp: val, cp: val, vp: val, a: Z, b: Z
 PRE [ tptr t_coo, tuint, tuint ]
    PROP(readable_share sh;
         0 <= a < Zlength (coo_entries coo);
         0 <= b < Zlength (coo_entries coo))
    PARAMS( p; Vint (Int.repr a); Vint (Int.repr b))
    SEP (coo_rep' sh coo maxn rp cp vp p)
 POST [ tint ]
    PROP()
    RETURN( Val.of_bool (negb (coord_leb (Znth b (coo_entries coo)) (Znth a (coo_entries coo)))) )
    SEP (coo_rep' sh coo maxn rp cp vp p).

Definition create_coo_matrix_spec :=
  DECLARE _create_coo_matrix
  WITH maxn: Z, rows: Z, cols: Z, gv: globals
  PRE [ tuint, tuint, tuint ]
    PROP(0 <= maxn <= Int.max_signed;
         0 <= rows < Int.max_signed;
         0 <= cols < Int.max_signed)
    PARAMS (Vint (Int.repr maxn); Vint (Int.repr rows); Vint (Int.repr cols)) GLOBALS (gv)
    SEP( mem_mgr gv )
  POST [ tptr t_coo ]
   EX (p: val) (rp cp vp: val),
    PROP ()
    RETURN (p)
    SEP(coo_rep' Ews (Build_coo_matrix _ rows cols nil) maxn rp cp vp p;
        coo_tokens Ews maxn rp cp vp p;
        mem_mgr gv).

(** [csr_find_result csr i j k]: [k] is the position of entry [(i,j)] in
  [csr_vals]/[csr_col_ind], or [Znth (i+1) (csr_row_ptr csr)] if [(i,j)]
  is not in the sparsity pattern. *)
Definition csr_find_result {t} (csr: csr_matrix t) (i j k: Z) : Prop :=
  let lo := Znth i (csr_row_ptr csr) in
  let hi := Znth (i+1) (csr_row_ptr csr) in
  (lo <= k < hi /\ Znth k (csr_col_ind csr) = j) \/
  (k = hi /\ forall k', lo <= k' < hi -> Znth k' (csr_col_ind csr) <> j).

Definition csr_find_spec :=
 DECLARE _csr_find
 WITH sh: share, csr: csr_matrix Tdouble, p: val, v: val, ci: val, rp: val, i: Z, j: Z
 PRE [ tptr t_csr, tuint, tuint ]
    PROP(readable_share sh;
         csr_matrix_wellformed csr;
         0 <= i < csr_rows csr; csr_rows csr <= Int.max_unsigned;
         csr_cols csr <= Int.max_unsigned;
         0 <= j <= Int.max_unsigned)
    PARAMS( p; Vint (Int.repr i); Vint (Int.repr j))
    SEP (csr_rep' sh csr v ci rp p)
 POST [ tuint ]
   EX k: Z,
    PROP(csr_find_result csr i j k)
    RETURN( Vint (Int.repr k) )
    SEP (csr_rep' sh csr v ci rp p).

(** [csr_add_at csr i k x] adds [x] to the value at position [k], provided
  [k] lies in row [i] (that is, [csr_find] found the entry). *)
Definition csr_add_at {t} (csr: csr_matrix t) (i k: Z) (x: ftype t) : csr_matrix t :=
  if zlt k (Znth (i+1) (csr_row_ptr csr))
  then {| csr_cols := csr_cols csr;
          csr_vals := upd_Znth k (csr_vals csr) (BPLUS (Znth k (csr_vals csr)) x);
          csr_col_ind := csr_col_ind csr;
          csr_row_ptr := csr_row_ptr csr |}
  else csr.

Definition add_to_csr_matrix_spec :=
 DECLARE _add_to_csr_matrix
 WITH sh: share, csr: csr_matrix Tdouble, p: val, v: val, ci: val, rp: val, i: Z, j: Z, x: ftype Tdouble
 PRE [ tptr t_csr, tuint, tuint, tdouble ]
    PROP(writable_share sh;
         csr_matrix_wellformed csr;
         0 <= i < csr_rows csr; csr_rows csr <= Int.max_unsigned;
         csr_cols csr <= Int.max_unsigned;
         0 <= j <= Int.max_unsigned;
         csr_graph csr i j)  (* (i,j) is already in the sparsity pattern *)
    PARAMS( p; Vint (Int.repr i); Vint (Int.repr j); Vfloat x)
    SEP (csr_rep' sh csr v ci rp p)
 POST [ tvoid ]
   EX k: Z,
    PROP(csr_find_result csr i j k)
    RETURN( )
    SEP (csr_rep' sh (csr_add_at csr i k x) v ci rp p).

(** [csr_frobenius_norm2 csr x]: [x] is the squared Frobenius norm of the matrix
  that [csr] represents, computed (up to [feq]) by [norm2] over its entries in
  row-major order.  Entries outside the sparsity pattern are zero, so they do not
  matter; the finiteness hypothesis is needed for that, as in the multiply specs.

  We do not reuse [spec_densemat.frobenius_norm2], because it sums in column-major order ([norm2 (column_major M)]), while
  [csr_matrix_norm2] sums row by row. *)
Definition csr_frobenius_norm2 {NAN: FPCore.Nans} {t} (csr: csr_matrix t) (x: ftype t) : Prop :=
  forall m, csr_to_matrix csr m ->
    Forall (Forall finite) m ->
    feq x (norm2 (concat m)).

(** [csr_matrix_norm2] returns the squared Frobenius norm of [csr]
  (see [csr_frobenius_norm2]). *)
Definition csr_matrix_norm2_spec :=
 DECLARE _csr_matrix_norm2
 WITH sh: share, csr: csr_matrix Tdouble, p: val, v: val, ci: val, rp: val
 PRE [ tptr t_csr ]
    PROP(readable_share sh;
         csr_matrix_wellformed csr;
         csr_rows csr <= Int.max_unsigned;
         Zlength (csr_vals csr) <= Int.max_signed)
    PARAMS( p )
    SEP (csr_rep' sh csr v ci rp p)
 POST [ tdouble ]
   EX s: ftype Tdouble,
    PROP(csr_frobenius_norm2 csr s)
    RETURN( Vfloat s )
    SEP (csr_rep' sh csr v ci rp p).

Definition SparseASI : funspecs := [
   csr_matrix_rows_spec;
   csr_row_vector_multiply_spec;
   csr_matrix_vector_multiply_byrows_spec;
   csr_matrix_vector_multiply_spec;
   csr_find_spec; add_to_csr_matrix_spec;
   coo_count_spec; swap_spec; coo_quicksort_spec; 
   add_to_coo_matrix_spec; coo_to_csr_matrix_spec;
   coo_less_spec; create_coo_matrix_spec;
   csr_matrix_norm2_spec
 ].


Definition sparse_imports := [fma_spec] ++ [spec_alloc.surely_malloc_spec'; spec_alloc.exit_spec]
                            ++ [spec_densemat.data_norm2_spec].

Definition Gprog: funspecs := sparse_imports ++ SparseASI.

Local Lemma BFMA_eq:  (* delete me!  seems no longer needed *)
   forall H H0 x y z,
  Binary.Bfma (fprec Tdouble) (femax Tdouble) H H0
    (@FPCompCert.FMA_NAN.fma_nan_pl 
          (FPCore.fprec FPCore.Tdouble) 
          (FPCore.femax FPCore.Tdouble) (FPCore.fprec_gt_one _)) 
     BinarySingleNaN.mode_NE x y z = 
  BFMA x y z.
Proof.
intros.
 unfold BFMA;
 f_equal; try apply proof_irr.
Qed.

