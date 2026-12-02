Require Import VST.floyd.proofauto.
From LAProof.C Require Import floatlib sparse sparse_model spec_sparse distinct.
Require Import VSTlib.spec_math.
From vcfloat Require Import FPStdCompCert FPStdLib.

Set Bullet Behavior "Strict Subproofs".

Open Scope logic.

Definition the_loop_body : statement.
let c := constr:(f_csr_matrix_vector_multiply) in
let c := eval red in c in 
match c with context [Sloop (Ssequence _ ?body)] =>
 exact body
end.
Defined.

Lemma csr_multiply_loop_body: 
 forall (Espec : OracleKind)  (sh1 sh2 sh3 : share)
   (m : val) (mval : matrix Tdouble)
   (v : val) (vval : vector Tdouble)
   (p : val) (partial_result: list val)
  (SH : readable_share sh1)
  (SH0 : readable_share sh2)
  (SH1 : writable_share sh3)
  (H : matrix_cols mval (Zlength vval))
  (H0 : matrix_rows mval < Int.max_unsigned)
  (H1 : Zlength vval < Int.max_unsigned)
  (H2 : Forall (Forall finite) mval)
  (FINvval: Forall finite vval)
  (H3 : 0 <= matrix_rows mval)
  (vp ci rp : val)
  (csr : csr_matrix Tdouble)
  (H4 : csr_to_matrix csr mval)
  (FRAME: mpred)
  (H5 : 0 <= 0 < Zlength (csr_row_ptr csr))
  (i : Z)
  (H6 : 0 <= i < matrix_rows mval),
semax (func_tycontext f_csr_matrix_vector_multiply Vprog Gprog [])
  (PROP ( )
   LOCAL (temp _i (Vint (Int.repr i));
   temp _next (Vint (Int.repr (Znth i (csr_row_ptr csr)))); 
   temp _row_ptr rp; temp _col_ind ci; temp _val vp;
   temp _rows (Vint (Int.repr (matrix_rows mval))); 
   temp _m m; temp _v v; temp _p p)
   SEP (FRAME;
   data_at sh1 (tarray tdouble (Zlength (csr_col_ind csr))) (map Vfloat (csr_vals csr)) vp;
   data_at sh1 (tarray tuint (Zlength (csr_col_ind csr)))
     (map Vint (map Int.repr (csr_col_ind csr))) ci;
   data_at sh1 (tarray tuint (matrix_rows mval + 1))
     (map Vint (map Int.repr (csr_row_ptr csr))) rp;
   data_at sh2 (tarray tdouble (Zlength vval)) (map Vfloat vval) v;
   data_at sh3 (tarray tdouble (matrix_rows mval)) partial_result p))
      the_loop_body
  (normal_ret_assert
    (EX r: ftype Tdouble,
     (PROP (feq r (dotprod (Znth i mval) vval))
      LOCAL (temp _i (Vint (Int.repr i));
      temp _next (Vint (Int.repr (Znth (i + 1) (csr_row_ptr csr))));
      temp _row_ptr rp; temp _col_ind ci; temp _val vp;
      temp _rows (Vint (Int.repr (matrix_rows mval))); 
      temp _m m; temp _v v; temp _p p)
      SEP (FRAME;
      data_at sh1 (tarray tdouble (Zlength (csr_col_ind csr))) (map Vfloat (csr_vals csr)) vp;
      data_at sh1 (tarray tuint (Zlength (csr_col_ind csr)))
        (map Vint (map Int.repr (csr_col_ind csr))) ci;
      data_at sh1 (tarray tuint (matrix_rows mval + 1))
        (map Vint (map Int.repr (csr_row_ptr csr))) rp;
      data_at sh2 (tarray tdouble (Zlength vval)) (map Vfloat vval) v;
      data_at sh3 (tarray tdouble (matrix_rows mval))
                   (upd_Znth i partial_result (Vfloat r)) p)))).
Proof.
intros.
unfold the_loop_body.
abbreviate_semax.
assert (CRS := H4).
assert (COLS := csr_to_matrix_cols _ _ H4).
destruct H4 as [? [? [? [? ?]]]].
forward.
forward.
assert(0 <= i + 1 < Zlength (csr_row_ptr csr))
  by (rewrite H4; unfold matrix_rows in H6; lia).
forward.

forward_loop 
  (EX h:Z, (PROP (Znth i (csr_row_ptr csr) <= h <= Znth (i+1) (csr_row_ptr csr) )
   LOCAL (
   temp _s (Vfloat (partial_row i h (csr_vals csr) (csr_col_ind csr) (csr_row_ptr csr) vval));
   temp _i (Vint (Int.repr i));
   temp _h (Vint  (Int.repr h));
   temp _next (Vint (Int.repr (Znth (i+1) (csr_row_ptr csr)))); 
   temp _row_ptr rp; temp _col_ind ci; temp _val vp;
   temp _rows (Vint (Int.repr (matrix_rows mval))); 
   temp _m m; temp _v v; temp _p p)
   SEP (FRAME;
   data_at sh1 (tarray tdouble (Zlength (csr_col_ind csr))) (map Vfloat (csr_vals csr)) vp;
   data_at sh1 (tarray tuint (Zlength (csr_col_ind csr)))
     (map Vint (map Int.repr (csr_col_ind csr))) ci;
   data_at sh1 (tarray tuint (matrix_rows mval + 1))
     (map Vint (map Int.repr (csr_row_ptr csr))) rp;
   data_at sh2 (tarray tdouble (Zlength vval)) (map Vfloat vval) v;
   data_at sh3 (tarray tdouble (matrix_rows mval)) partial_result p)))
  break:
  (EX r: ftype Tdouble,
   PROP (feq r (dotprod (Znth i mval) vval))
   LOCAL (
   temp _s (Vfloat r);
   temp _i (Vint (Int.repr i));
   temp _next (Vint (Int.repr (Znth (i+1) (csr_row_ptr csr)))); 
   temp _row_ptr rp; temp _col_ind ci; temp _val vp;
   temp _rows (Vint (Int.repr (matrix_rows mval))); 
   temp _m m; temp _v v; temp _p p)
   SEP (FRAME;
   data_at sh1 (tarray tdouble (Zlength (csr_col_ind csr))) (map Vfloat (csr_vals csr)) vp;
   data_at sh1 (tarray tuint (Zlength (csr_col_ind csr)))
     (map Vint (map Int.repr (csr_col_ind csr))) ci;
   data_at sh1 (tarray tuint (matrix_rows mval + 1))
     (map Vint (map Int.repr (csr_row_ptr csr))) rp;
   data_at sh2 (tarray tdouble (Zlength vval)) (map Vfloat vval) v;
   data_at sh3 (tarray tdouble (matrix_rows mval)) partial_result p)).
-
EExists. entailer!.
split.
clear - H6 H11 H9. list_solve.
 erewrite partial_row_start; try eassumption. reflexivity.
-
Intros h.
 assert (Znth (i+1) (csr_row_ptr csr) <= Int.max_unsigned) by list_solve.
forward_if.
 +
  assert (0 <= Znth i (csr_row_ptr csr)) by list_solve.
  rewrite Int.unsigned_repr in H14 by list_solve.
  rewrite Int.unsigned_repr in H14 
     by (clear - H4 H6 H9; unfold matrix_rows in H6; list_solve).
  forward.
  apply prop_right. rewrite H8. unfold matrix_rows in *; list_solve.
  entailer!.
   change float with (ftype Tdouble) in *.
   unfold matrix_rows in *.
   rewrite Znth_map. hnf; auto.
   clear - H7 H14 H12 H6 H9 H4. list_solve.
  assert (0 <= h < Zlength (csr_col_ind csr))
    by (rewrite H8; clear - H7 H14 H12 H6 H9 H4; unfold matrix_rows in *;  list_solve).
  forward.
  assert (0 <= Znth h (csr_col_ind csr) < Zlength vval). {
     assert (Znth i (csr_row_ptr csr) <= h < Znth (i+1) (csr_row_ptr csr)) by lia.
     assert (Znth (i+1) (csr_row_ptr csr) <= Zlength (csr_col_ind csr)) by list_solve.
     clear - COLS H H17 H14 H6 H10 H15 H18.
      specialize (H10 _ H6).
      replace (Znth h (csr_col_ind csr)) with 
              (Znth (h-Znth i (csr_row_ptr csr)) (sublist (Znth i (csr_row_ptr csr)) (Znth (i+1) (csr_row_ptr csr)) (csr_col_ind csr)))
         by list_solve.

  pose proof (csr_row_rep_col_range _ _ _ _ H10).
  specialize (H0 (h - Znth i (csr_row_ptr csr))).
  autorewrite with sublist in H0. autorewrite with sublist. 
  rewrite <- (sublist.Forall_Znth _ _ _ H6 H), (sublist.Forall_Znth _ _ _ H6 COLS).
  apply H0. list_solve.
  }
  forward.
  change float with (ftype Tdouble) in *.
  rewrite (@Znth_map (ftype Tdouble) _ _ _ h Vfloat) by rep_lia.
  rewrite (@Znth_map (ftype Tdouble) _ _ _ (Znth h (csr_col_ind csr))) by rep_lia.
  forward_call (Znth h (csr_vals csr), Znth (Znth h (csr_col_ind csr)) vval, partial_row i h (csr_vals csr) (csr_col_ind csr) (csr_row_ptr csr) vval).
  forward.
  Exists (h+1).
  entailer!.
  erewrite partial_row_next; try eassumption; try lia.
  reflexivity.
+
 forward. 
 Exists (partial_row i h (csr_vals csr) (csr_col_ind csr) (csr_row_ptr csr) vval).
 entailer!. 
 replace h with (Znth (i+1) (csr_row_ptr csr)).
 erewrite partial_row_end; try eassumption.
 unfold matrix_vector_mult.
 rewrite Znth_map by lia. reflexivity.
  rewrite <- (sublist.Forall_Znth _ _ _ H6 H), (sublist.Forall_Znth _ _ _ H6 COLS); auto.
 clear - H14 H13 H12 H9 H4 H0 H10 H6.
 specialize (H10 i H6).
 unfold matrix_rows in *.
  rewrite Int.unsigned_repr in H14 by list_solve.
  rewrite Int.unsigned_repr in H14 
     by (clear - H4 H6 H9; unfold matrix_rows in H6; list_solve).
 lia.
-
Intros r.
forward.
Exists r.
entailer!.
Qed.

Lemma body_csr_matrix_vector_multiply: semax_body Vprog Gprog f_csr_matrix_vector_multiply csr_matrix_vector_multiply_spec.
Proof.
start_function.
rename H into H'. rename H0 into H; rename H1 into H0; rename H2 into H1;
rename H3 into H2; rename H4 into FINmval.
assert (0 <= matrix_rows mval) by (unfold matrix_rows; rep_lia).
unfold csr_rep'. Intros.
forward.
forward.
forward.
forward.
freeze FR1 := (data_at sh1 _ _ _).
(*assert_PROP (0 <= 0 < csr_rows csr + 1)
 by (entailer!!; rewrite (csr_to_matrix_rows _ _ H'); lia).*)
assert_PROP (0 <= 0 < Zlength (csr_row_ptr csr)) as H4'
  by (entailer!; rewrite !Zlength_map in H11; rewrite H11, (csr_to_matrix_rows _ _ H');lia). 
forward.
  entailer!!. rewrite (csr_to_matrix_rows _ _ H'); lia.
forward_for_simple_bound (matrix_rows mval)
  (EX i:Z, EX result: list (ftype Tdouble),
   PROP(Forall2 feq result (sublist 0 i (matrix_vector_mult mval vval))) 
   LOCAL (temp _next (Vint (Int.repr (Znth i (csr_row_ptr csr)))); 
   temp _row_ptr rp; temp _col_ind ci; temp _val vp;
   temp _rows (Vint (Int.repr (matrix_rows mval))); 
   temp _m m; temp _v v; temp _p p)
   SEP (FRZL FR1;
   data_at sh1 (tarray tdouble (Zlength (csr_col_ind csr))) (map Vfloat (csr_vals csr)) vp;
   data_at sh1 (tarray tuint (Zlength (csr_col_ind csr)))
     (map Vint (map Int.repr (csr_col_ind csr))) ci;
   data_at sh1 (tarray tuint (matrix_rows mval + 1))
     (map Vint (map Int.repr (csr_row_ptr csr))) rp;
   data_at sh2 (tarray tdouble (Zlength vval)) (map Vfloat vval) v;
   data_at sh3 (tarray tdouble (matrix_rows mval)) 
      (map Vfloat result ++ Zrepeat Vundef (matrix_rows mval - i)) p))%assert.
-
Exists (@nil (ftype Tdouble)). simpl app.
entailer!!.
   f_equal; f_equal; symmetry; apply csr_to_matrix_rows; auto.
   rewrite (csr_to_matrix_rows _ _ H'). cancel.  
-
Intros.
eapply semax_post_flipped'.
eapply csr_multiply_loop_body; eassumption; auto.
Intros r.
Exists (result ++ [r]).
entailer!!. {
  clear - H4 H5 H6.
  assert (matrix_rows mval = Zlength (matrix_vector_mult mval vval)). {
    unfold matrix_vector_mult. rewrite Zlength_map. reflexivity.
  }
  rewrite (sublist_split 0 i (i+1)) by list_solve.
  rewrite sublist_len_1 by list_solve.
  apply Forall2_app; auto.
  constructor; auto.
  unfold matrix_vector_mult. rewrite Znth_map by auto. auto.
}
apply derives_refl'. f_equal.
assert (Zlength result = i). {
 apply Forall2_Zlength in H5. 
 clear - H5 H4. unfold matrix_rows, matrix_vector_mult in *. list_solve.
}
clear - H7 H4.
unfold matrix_rows in *.
rewrite upd_Znth_app2
 by list_solve.
rewrite !map_app.
rewrite <- app_assoc.
f_equal.
list_solve.
-
Intros result.
Exists result.
rewrite Z.sub_diag, Zrepeat_0, app_nil_r.
thaw FR1.
entailer!.
clear - H4.
unfold matrix_rows, matrix_vector_mult in *.
rewrite sublist_same in H4 by list_solve. auto.
unfold csr_rep'.
rewrite (csr_to_matrix_rows _ _ H').
cancel.
Qed.

Lemma body_create_coo_matrix : semax_body Vprog Gprog f_create_coo_matrix create_coo_matrix_spec.
Proof.
start_function.
forward_call (spec_alloc.surely_malloc_spec_sub t_coo) gv.  (* p = surely_malloc(sizeof( *p)); *)
Intros p.
forward_call (spec_alloc.surely_malloc_spec_sub (tarray tuint maxn)) gv.  (* row_ind *)
  entailer!!; simpl; do 3 f_equal; rep_lia.
  simpl; rep_lia.
Intros rp.
forward.
forward_call (spec_alloc.surely_malloc_spec_sub (tarray tuint maxn)) gv.  (* col_ind *)
  entailer!!; simpl; do 3 f_equal; rep_lia.
  simpl; rep_lia.
Intros cp.
forward.
forward_call (spec_alloc.surely_malloc_spec_sub (tarray tdouble maxn)) gv.  (* val *)
  entailer!!; simpl; do 3 f_equal; rep_lia.
  simpl; rep_lia.
Intros vp.
forward.
forward.  (* p->n=0; *)
forward.  (* p->maxn=maxn; *)
forward.  (* p->rows=rows; *)
forward.  (* p->cols=cols; *)
forward.  (* return p; *)
Exists p rp cp vp.
unfold coo_rep', coo_tokens; simpl.
entailer!!.
- split; [list_solve |].
  unfold coo_matrix_wellformed; simpl; split; [lia | constructor].
- change (Zrepeat Vundef maxn) with (default_val (tarray tuint maxn)).
  unfold data_at_, field_at_, data_at.
  cancel.
Qed.

Lemma body_coo_less : semax_body Vprog Gprog f_coo_less coo_less_spec.
Proof.
start_function.
unfold coo_rep'. Intros.
assert (WF := H5).
destruct H5 as [_ HF]. rewrite Forall_Znth in HF.
set (el := coo_entries coo) in *.
destruct (HF a H) as [Hra Hca].
destruct (HF b H0) as [Hrb Hcb].
forward.
forward.  (* ra = p->row_ind[a]; *)
  { rewrite Znth_app1, Znth_map by list_solve. entailer!!. }
rewrite Znth_app1, Znth_map by list_solve.
forward.
forward.  (* rb = p->row_ind[b]; *)
  { rewrite Znth_app1, Znth_map by list_solve. entailer!!. }
rewrite Znth_app1, Znth_map by list_solve.
forward_if.
- (* ra < rb *)
  forward.
  unfold coo_rep'; entailer!!.
  destruct (Znth a el) as [[ra ca] xa], (Znth b el) as [[rb cb] xb].
  simpl in *. unfold coord_leb; simpl.
  destruct (Z.ltb_spec rb ra), (Z.eqb_spec rb ra), (Z.leb_spec cb ca); try lia; reflexivity.
- forward_if.
  + (* ra > rb *)
    forward.
    unfold coo_rep'; entailer!!.
    destruct (Znth a el) as [[ra ca] xa], (Znth b el) as [[rb cb] xb].
    simpl in *. unfold coord_leb; simpl.
    destruct (Z.ltb_spec rb ra), (Z.eqb_spec rb ra), (Z.leb_spec cb ca); try lia; reflexivity.
  + forward.
    forward.  (* p->col_ind[a] *)
      { rewrite Znth_app1, Znth_map by list_solve. entailer!!. }
    rewrite Znth_app1, Znth_map by list_solve.
    forward.
    forward.  (* p->col_ind[b] *)
      { rewrite Znth_app1, Znth_map by list_solve. entailer!!. }
    rewrite Znth_app1, Znth_map by list_solve.
    forward.
    unfold coo_rep'; entailer!!.
    destruct (Znth a el) as [[ra ca] xa], (Znth b el) as [[rb cb] xb].
    simpl in *. unfold coord_leb; simpl.
    unfold Int.ltu; rewrite !Int.unsigned_repr by rep_lia.
    destruct (zlt ca cb), (Z.ltb_spec rb ra), (Z.eqb_spec rb ra), (Z.leb_spec cb ca);
      try lia; reflexivity.
Qed.


(** * Verification of [coo_quicksort] *)

(** The proof follows the structure of the verification of qsort3 in
  https://github.com/cverified/cbench-vst/tree/master/qsort, but since
  [coo_quicksort] works with unsigned indices instead of pointers, the
  invariants are stated pointwise over indices. *)


Definition perm_within {A} {INH: Inhabitant A} (lo hi: Z) (al bl: list A) : Prop :=
  Permutation al bl /\ forall i, 0 <= i < lo \/ hi <= i -> Znth i bl = Znth i al.

Definition swap_list {A} {INH: Inhabitant A} (a b: Z) (l: list A) : list A :=
  upd_Znth a (upd_Znth b l (Znth a l)) (Znth b l).

Section PermWithin.
Context {A: Type} {INH: Inhabitant A}.

Lemma perm_within_refl: forall lo hi (al: list A), perm_within lo hi al al.
Proof. split; auto. Qed.

Lemma perm_within_trans: forall lo hi lo' hi' (al bl cl: list A),
  lo <= lo' -> hi' <= hi ->
  perm_within lo hi al bl -> perm_within lo' hi' bl cl -> perm_within lo hi al cl.
Proof.
intros ? ? ? ? ? ? ? ? ? [? ?] [? ?].
split. eapply Permutation_trans; eassumption.
intros. rewrite H4 by lia. auto.
Qed.

Lemma perm_within_trans': forall lo hi (al bl cl: list A),
  perm_within lo hi al bl -> perm_within lo hi bl cl -> perm_within lo hi al cl.
Proof. intros. eapply perm_within_trans; eauto; lia. Qed.

Lemma perm_within_Zlength: forall lo hi (al bl: list A),
  perm_within lo hi al bl -> Zlength bl = Zlength al.
Proof. intros ? ? ? ? [? _]. symmetry; apply Permutation_Zlength; auto. Qed.

Lemma Znth_swap_list_a: forall a b (l: list A),
  0 <= a < Zlength l -> 0 <= b < Zlength l -> Znth a (swap_list a b l) = Znth b l.
Proof. intros. unfold swap_list. list_solve. Qed.

Lemma Znth_swap_list_b: forall a b (l: list A),
  0 <= a < Zlength l -> 0 <= b < Zlength l -> Znth b (swap_list a b l) = Znth a l.
Proof.
intros. unfold swap_list. destruct (zeq a b).
- subst. rewrite upd_Znth_same by list_solve. auto.
- rewrite Znth_upd_Znth_diff by auto. rewrite upd_Znth_same by auto. auto.
Qed.

Lemma Znth_swap_list_other: forall a b i (l: list A),
  i <> a -> i <> b -> Znth i (swap_list a b l) = Znth i l.
Proof.
intros. unfold swap_list.
destruct (zlt i 0). rewrite !Znth_underflow by auto. auto.
destruct (zlt i (Zlength l)).
rewrite !Znth_upd_Znth_diff by auto. auto.
rewrite !Znth_overflow by list_solve. auto.
Qed.

Lemma Zlength_swap_list: forall a b (l: list A), Zlength (swap_list a b l) = Zlength l.
Proof. intros. unfold swap_list. list_solve. Qed.

Lemma Permutation_swap_list: forall a b (l: list A),
  0 <= a < Zlength l -> 0 <= b < Zlength l -> Permutation l (swap_list a b l).
Proof.
assert (forall a b (l: list A), 0 <= a < b -> b < Zlength l ->
          Permutation l (swap_list a b l)). {
 intros.
 assert (E: sublist 0 a l ++ [Znth a l] ++ sublist (a+1) b l ++ [Znth b l] ++ sublist (b+1) (Zlength l) l = l). {
   rewrite <- !sublist_len_1 by lia.
   rewrite !sublist_rejoin by lia.
   apply sublist_same; lia.
 }
 rewrite <- E at 1. clear E.
 replace (swap_list a b l) with
    (sublist 0 a l ++ [Znth b l] ++ sublist (a+1) b l ++ [Znth a l] ++ sublist (b+1) (Zlength l) l).
 2:{
   symmetry; apply Znth_eq_ext.
   rewrite Zlength_swap_list; list_solve.
   intros i Hi; rewrite Zlength_swap_list in Hi.
   destruct (zeq i a); [subst; rewrite Znth_swap_list_a by lia; list_solve | ].
   destruct (zeq i b); [subst; rewrite Znth_swap_list_b by lia; list_solve | ].
   rewrite Znth_swap_list_other by lia; list_solve.
 }
 simpl.
 apply Permutation_app_head.
 set (x := Znth a l). set (y := Znth b l).
 set (u := sublist (a+1) b l). set (v := sublist _ _ l).
 eapply perm_trans. apply perm_skip. apply Permutation_sym. apply Permutation_middle.
 eapply perm_trans. apply perm_swap.
 apply perm_skip. apply Permutation_middle.
}
intros.
destruct (Z.lt_trichotomy a b) as [?|[?|?]].
- apply H; lia.
- subst. unfold swap_list. rewrite upd_Znth_twice by lia. rewrite upd_Znth_triv by (first [lia | reflexivity]). auto.
- replace (swap_list a b l) with (swap_list b a l).
  apply H; lia.
  apply Znth_eq_ext; [rewrite !Zlength_swap_list; auto | ].
  intros i Hi; rewrite Zlength_swap_list in Hi.
  destruct (zeq i a); [subst; rewrite Znth_swap_list_a, Znth_swap_list_b by lia; auto | ].
  destruct (zeq i b); [subst; rewrite Znth_swap_list_a, Znth_swap_list_b by lia; auto | ].
  rewrite !Znth_swap_list_other by lia; auto.
Qed.

Lemma perm_within_swap: forall lo hi a b (l: list A),
  lo <= a < hi -> lo <= b < hi -> 0 <= a < Zlength l -> 0 <= b < Zlength l ->
  perm_within lo hi l (swap_list a b l).
Proof.
intros. split.
apply Permutation_swap_list; auto.
intros. apply Znth_swap_list_other; lia.
Qed.

(** If [bl] is a permutation of [al] that agrees outside [lo,hi), then any range
   [a,b) containing [lo,hi) holds the same multiset of elements. *)
Lemma perm_within_sublist: forall lo hi (al bl: list A) a b,
  perm_within lo hi al bl -> 0 <= a <= lo -> hi <= b <= Zlength al -> a <= b ->
  Permutation (sublist a b al) (sublist a b bl).
Proof.
intros.
pose proof (perm_within_Zlength _ _ _ _ H).
destruct H as [H H4].
assert (sublist 0 a bl = sublist 0 a al). {
  apply Znth_eq_ext. list_solve.
  intros. rewrite Zlength_sublist in H5 by list_solve.
  rewrite !Znth_sublist by list_solve. apply H4. lia.
}
assert (sublist b (Zlength al) bl = sublist b (Zlength al) al). {
  apply Znth_eq_ext. list_solve.
  intros. rewrite Zlength_sublist in H6 by list_solve.
  rewrite !Znth_sublist by list_solve. apply H4. lia.
}
assert (Permutation (sublist 0 a al ++ sublist a b al ++ sublist b (Zlength al) al)
                    (sublist 0 a bl ++ sublist a b bl ++ sublist b (Zlength al) bl)). {
  rewrite !sublist_rejoin by lia.
  rewrite (sublist_same 0 (Zlength al) al), (sublist_same 0 (Zlength al) bl) by lia. auto.
}
rewrite H5, H6 in H7.
apply Permutation_app_inv_l in H7.
apply Permutation_app_inv_r in H7.
auto.
Qed.

Lemma perm_within_range: forall lo hi (al bl: list A) (P: A -> Prop) a b,
  perm_within lo hi al bl -> 0 <= a <= lo -> hi <= b <= Zlength al ->
  (forall i, a <= i < b -> P (Znth i al)) -> forall i, a <= i < b -> P (Znth i bl).
Proof.
intros.
pose proof (perm_within_Zlength _ _ _ _ H).
assert (Forall P (sublist a b bl)). {
  eapply Permutation_Forall.
  apply (perm_within_sublist lo hi al bl a b); auto; lia.
  apply Forall_Znth. intros. rewrite Zlength_sublist in H5 by list_solve.
  rewrite Znth_sublist by list_solve. apply H2. lia.
}
rewrite Forall_Znth in H5.
specialize (H5 (i-a)).
rewrite Zlength_sublist, Znth_sublist in H5 by list_solve.
replace (i-a+a) with i in H5 by lia.
apply H5. lia.
Qed.

Lemma perm_within_outside: forall lo hi (al bl: list A) i,
  perm_within lo hi al bl -> 0 <= i < lo \/ hi <= i -> Znth i bl = Znth i al.
Proof. intros ? ? ? ? ? [_ ?]. auto. Qed.

Lemma perm_within_Permutation: forall lo hi (al bl: list A),
  perm_within lo hi al bl -> Permutation al bl.
Proof. intros ? ? ? ? [? _]. auto. Qed.

Lemma perm_within_prefix: forall lo hi (al bl: list A),
  perm_within lo hi al bl -> 0 <= lo <= Zlength al -> sublist 0 lo bl = sublist 0 lo al.
Proof.
intros.
pose proof (perm_within_Zlength _ _ _ _ H).
apply Znth_eq_ext. list_solve.
intros. rewrite Zlength_sublist in H2 by list_solve.
rewrite !Znth_sublist by list_solve. apply (perm_within_outside lo hi); auto; lia.
Qed.

Lemma perm_within_suffix: forall lo hi (al bl: list A),
  perm_within lo hi al bl -> 0 <= hi <= Zlength al ->
  sublist hi (Zlength al) bl = sublist hi (Zlength al) al.
Proof.
intros.
pose proof (perm_within_Zlength _ _ _ _ H).
apply Znth_eq_ext. list_solve.
intros. rewrite Zlength_sublist in H2 by list_solve.
rewrite !Znth_sublist by list_solve. apply (perm_within_outside lo hi); auto; lia.
Qed.

Lemma perm_within_i: forall lo hi (al bl: list A),
  0 <= lo <= hi -> hi <= Zlength al ->
  Permutation al bl ->
  sublist 0 lo bl = sublist 0 lo al ->
  sublist hi (Zlength al) bl = sublist hi (Zlength al) al ->
  perm_within lo hi al bl.
Proof.
intros.
pose proof (Permutation_Zlength _ _ H1).
split; auto.
intros.
destruct H5.
- assert (Znth i (sublist 0 lo bl) = Znth i (sublist 0 lo al)) by congruence.
  rewrite !Znth_sublist in H6 by lia. rewrite !Z.add_0_r in H6. auto.
- destruct (zlt i (Zlength al)).
  + assert (Znth (i-hi) (sublist hi (Zlength al) bl) = Znth (i-hi) (sublist hi (Zlength al) al)) by congruence.
    rewrite !Znth_sublist in H6 by lia. rewrite !Z.sub_add in H6. auto.
  + rewrite !Znth_overflow by lia. auto.
Qed.

End PermWithin.

(** * Order facts about [coord_le] *)

Section Order.
Context {t: type}.

Lemma coord_le_refl: forall (a: Z*Z*ftype t), coord_le a a.
Proof. intros. unfold coord_le; lia. Qed.

Lemma coord_le_trans: forall (a b c: Z*Z*ftype t), coord_le a b -> coord_le b c -> coord_le a c.
Proof. unfold coord_le; intros; lia. Qed.

Lemma coord_le_total: forall (a b: Z*Z*ftype t), ~ coord_le a b -> coord_le b a.
Proof. unfold coord_le; intros; lia. Qed.

Lemma coord_less_true: forall (a b: Z*Z*ftype t),
  negb (coord_leb b a) = true -> coord_le a b /\ ~ coord_le b a.
Proof.
intros. destruct (reflect_coord_le b a); try discriminate.
split; auto. apply coord_le_total; auto.
Qed.

Lemma coord_less_false: forall (a b: Z*Z*ftype t),
  negb (coord_leb b a) = false -> coord_le b a.
Proof.
intros. destruct (reflect_coord_le b a); try discriminate. auto.
Qed.

End Order.

Section Sorting.
Context {t: type}.

(** [qs_left base n lo bl]: the elements of [bl] in [base,lo) are sorted and
   each is below every element to its right in [base,base+n). *)
Definition qs_left (base n lo: Z) (bl: list (Z*Z*ftype t)) : Prop :=
  forall i j, base <= i < lo -> i <= j < base + n -> coord_le (Znth i bl) (Znth j bl).

(** [qs_right base n hi bl]: the elements of [bl] in (hi,base+n) are sorted and
   each is above every element to its left in [base,base+n). *)
Definition qs_right (base n hi: Z) (bl: list (Z*Z*ftype t)) : Prop :=
  forall i j, base <= i <= j -> hi < j < base + n -> coord_le (Znth i bl) (Znth j bl).

Lemma sorted_sublist_pointwise: forall (l: list (Z*Z*ftype t)) a b,
  0 <= a -> b <= Zlength l ->
  sorted coord_le (sublist a b l) -> forall i j, a <= i <= j /\ j < b -> coord_le (Znth i l) (Znth j l).
Proof.
intros.
destruct (zeq i j). subst. apply coord_le_refl.
pose proof (sorted_e _ H1 (i-a) (j-a)).
rewrite !Znth_sublist, !Z.sub_add in H3 by lia.
apply H3; list_solve.
Qed.

Lemma pointwise_sorted_sublist: forall (l: list (Z*Z*ftype t)) a b,
  0 <= a <= b -> b <= Zlength l ->
  (forall i j, a <= i <= j /\ j < b -> coord_le (Znth i l) (Znth j l)) -> sorted coord_le (sublist a b l).
Proof.
intros.
apply sorted_i. apply CoordPO.
intros.
rewrite Zlength_sublist in H3 by lia.
rewrite !Znth_sublist by lia.
apply H1; lia.
Qed.

Lemma qs_left_perm: forall base n lo hi bl bl',
  0 <= base -> base <= lo -> hi < base + n -> base + n <= Zlength bl ->
  perm_within lo (hi+1) bl bl' -> qs_left base n lo bl -> qs_left base n lo bl'.
Proof.
intros. intros i j ? ?.
rewrite (perm_within_outside _ _ _ _ i H3) by lia.
revert j H6.
apply (perm_within_range lo (hi+1) bl bl' (coord_le (Znth i bl)) i (base+n));
  first [assumption | lia | intros; apply H4; lia].
Qed.

Lemma qs_right_perm: forall base n lo hi bl bl',
  0 <= base -> base <= lo -> hi < base + n -> base + n <= Zlength bl ->
  perm_within lo (hi+1) bl bl' -> qs_right base n hi bl -> qs_right base n hi bl'.
Proof.
intros. intros i j ? ?.
rewrite (perm_within_outside _ _ _ _ j H3) by lia.
apply (perm_within_range lo (hi+1) bl bl' (fun x => coord_le x (Znth j bl)) base (j+1));
  first [assumption | lia | intros; apply H4; lia].
Qed.

(** The two recursive-call cases of the quicksort while-loop body.
  After partitioning, [lo,left) is below the pivot [pv] and (right,hi] is above it. *)
Lemma qs_step_right: forall base n lo hi left right pv (bl: list (Z*Z*ftype t)),
  base <= lo -> hi < base + n ->
  lo <= right -> right + 1 <= left <= right + 2 -> left <= hi + 1 ->
  qs_left base n lo bl -> qs_right base n hi bl ->
  (forall i, lo <= i < left -> coord_le (Znth i bl) pv) ->
  (forall i, right < i <= hi -> coord_le pv (Znth i bl)) ->
  (forall i j, left <= i <= j /\ j <= hi -> coord_le (Znth i bl) (Znth j bl)) ->
  qs_right base n right bl.
Proof.
intros. intros i j ? ?.
destruct (zlt hi j). apply H5; lia.
destruct (zlt i lo). apply H4; lia.
destruct (zlt i left). eapply coord_le_trans; [apply H6 | apply H7]; lia.
apply H8; lia.
Qed.

Lemma qs_step_left: forall base n lo hi left right pv (bl: list (Z*Z*ftype t)),
  base <= lo -> hi < base + n ->
  lo <= right -> right + 1 <= left <= right + 2 -> left <= hi + 1 ->
  qs_left base n lo bl -> qs_right base n hi bl ->
  (forall i, lo <= i < left -> coord_le (Znth i bl) pv) ->
  (forall i, right < i <= hi -> coord_le pv (Znth i bl)) ->
  (forall i j, lo <= i <= j /\ j <= right -> coord_le (Znth i bl) (Znth j bl)) ->
  qs_left base n left bl.
Proof.
intros. intros i j ? ?.
destruct (zlt i lo). apply H4; lia.
destruct (zlt hi j). apply H5; lia.
destruct (zlt right j). eapply coord_le_trans; [apply H6 | apply H7]; lia.
apply H8; lia.
Qed.

Lemma qs_done: forall base n lo hi (bl: list (Z*Z*ftype t)),
  0 <= base -> base + n <= Zlength bl ->
  hi <= lo <= hi + 1 ->
  qs_left base n lo bl -> qs_right base n hi bl ->
  sorted coord_le (sublist base (base+n) bl).
Proof.
intros.
destruct (zlt n 0). rewrite sublist_nil_gen by lia. constructor.
apply pointwise_sorted_sublist; try lia.
intros.
destruct (zlt i lo). apply H2; lia.
destruct (zlt hi j). apply H3; lia.
assert (i=j) by lia. subst. apply coord_le_refl.
Qed.

End Sorting.


Definition coo_upd (coo: coo_matrix Tdouble) (bl: list (Z*Z*ftype Tdouble)) : coo_matrix Tdouble :=
  {| coo_rows := coo_rows coo; coo_cols := coo_cols coo; coo_entries := bl |}.

Lemma coo_upd_eta: forall coo, coo_upd coo (coo_entries coo) = coo.
Proof. destruct coo; reflexivity. Qed.

Lemma coo_upd_eq: forall coo coo',
  coo_rows coo' = coo_rows coo -> coo_cols coo' = coo_cols coo ->
  coo' = coo_upd coo (coo_entries coo').
Proof. destruct coo'; simpl; intros; subst; reflexivity. Qed.

Lemma coo_upd_wellformed: forall coo bl,
  coo_matrix_wellformed coo -> Permutation (coo_entries coo) bl ->
  coo_matrix_wellformed (coo_upd coo bl).
Proof.
intros. apply (coo_matrix_wellformed_equiv coo); auto.
split3; auto.
Qed.

Lemma shru1_repr: forall x, 0 <= x <= Int.max_unsigned ->
  Int.shru (Int.repr x) (Int.repr 1) = Int.repr (x / 2).
Proof.
intros. rewrite Int.shru_div_two_p, !Int.unsigned_repr by rep_lia. reflexivity.
Qed.

Lemma qs_call_post: forall coo bl coo' base n,
  coo_matrix_equiv (coo_upd coo bl) coo' ->
  sublist 0 base (coo_entries coo') = sublist 0 base bl ->
  sublist (base+n) (Zlength bl) (coo_entries coo') = sublist (base+n) (Zlength bl) bl ->
  0 <= base <= base + n -> base + n <= Zlength bl ->
  coo' = coo_upd coo (coo_entries coo') /\ perm_within base (base+n) bl (coo_entries coo').
Proof.
intros. destruct H as [? [? ?]]. simpl in *.
split. apply coo_upd_eq; auto.
apply perm_within_i; auto; lia.
Qed.

Lemma typed_true_of_bool: forall b: bool, typed_true tint (if b then Vtrue else Vfalse) -> b = true.
Proof. destruct b; intros; auto. inv H. Qed.

Lemma typed_false_of_bool: forall b: bool, typed_false tint (if b then Vtrue else Vfalse) -> b = false.
Proof. destruct b; intros; auto. inv H. Qed.

(** Replace the abstract [coo'] returned by [swap] with [coo_upd coo (swap_list a b bl)]. *)
Ltac after_swap coo :=
  let c := fresh "coo'" in
  Intros c;
  match goal with H1: coo_rows c = _, H2: coo_cols c = _, H3: coo_entries c = _ |- _ =>
    rewrite (coo_upd_eq coo c H1 H2), H3; clear H1 H2 H3 c;
    simpl coo_entries;
    match goal with |- context [upd_Znth ?a (upd_Znth ?b ?l (Znth ?a ?l)) (Znth ?b ?l)] =>
      fold (swap_list a b l)
    end
  end.

Lemma body_coo_quicksort: semax_body Vprog Gprog f_coo_quicksort coo_quicksort_spec.
Proof.
start_function.
assert_PROP (Zlength (coo_entries coo) <= Int.max_signed) as Hmax. {
  unfold coo_rep'. entailer!.
}
forward_if (n <> 0).
- forward.
  Exists coo. entailer!!.
  split. apply coo_matrix_equiv_refl.
  rewrite sublist_nil. constructor.
- forward. entailer!.
- Intros.
  forward.
  forward.
  rewrite add_repr, sub_repr.
  forward_while
   (EX lo: Z, EX hi: Z, EX bl: list (Z*Z*ftype Tdouble),
     PROP (base <= lo <= hi + 1; base <= hi < base + n;
           perm_within base (base+n) (coo_entries coo) bl;
           qs_left base n lo bl; qs_right base n hi bl)
     LOCAL (temp _lo (Vint (Int.repr lo)); temp _hi (Vint (Int.repr hi)); temp _p p)
     SEP (coo_rep' sh (coo_upd coo bl) maxn rp cp vp p)).
  + Exists base (base+n-1) (coo_entries coo).
    rewrite coo_upd_eta.
    entailer!!.
    split3; [apply perm_within_refl | intros ? ? ? ?; lia | intros ? ? ? ?; lia].
  + entailer!.
  + assert (Hlen := perm_within_Zlength _ _ _ _ H5).
    assert (Hperm := perm_within_Permutation _ _ _ _ H5).
    assert (WF: coo_matrix_wellformed (coo_upd coo bl)) by (apply coo_upd_wellformed; auto).
    forward.
    rewrite sub_repr, shru1_repr, add_repr by rep_lia.
    set (mid := lo + (hi - lo) / 2).
    assert (Hmid: lo <= mid < hi). {
      subst mid. pose proof (Z.div_pos (hi-lo) 2 ltac:(lia) ltac:(lia)).
      pose proof (Z.div_lt (hi-lo) 2 ltac:(lia) ltac:(lia)). lia.
    }
    clearbody mid.
    (* median of three *)
    forward_call (sh, coo_upd coo bl, p, maxn, rp, cp, vp, mid, lo).  (* t'1 = coo_less(p,mid,lo) *)
      { simpl; lia. }
    simpl coo_entries.
    forward_if (EX bl1: list (Z*Z*ftype Tdouble),
      PROP (perm_within lo (hi+1) bl bl1; coord_le (Znth lo bl1) (Znth mid bl1))
      LOCAL (temp _mid (Vint (Int.repr mid)); temp _lo (Vint (Int.repr lo));
             temp _hi (Vint (Int.repr hi)); temp _p p)
      SEP (coo_rep' sh (coo_upd coo bl1) maxn rp cp vp p)).
    { apply typed_true_of_bool, coord_less_true in H8. destruct H8 as [H8 _].
      forward_call (sh, coo_upd coo bl, p, maxn, rp, cp, vp, mid, lo).  (* swap(p,mid,lo) *)
        { simpl; split; auto; lia. }
      after_swap coo.
      Exists (swap_list mid lo bl).
      entailer!!.
      split. apply perm_within_swap; lia.
      rewrite Znth_swap_list_a, Znth_swap_list_b by lia. auto.
    }
    { apply typed_false_of_bool, coord_less_false in H8.
      forward.
      Exists bl. entailer!!. apply perm_within_refl.
    }
    Intros bl1.
    assert (Hlen1 := perm_within_Zlength _ _ _ _ H8).
    assert (WF1: coo_matrix_wellformed (coo_upd coo bl1))
      by (apply coo_upd_wellformed; eauto using Permutation_trans, perm_within_Permutation).
    forward_call (sh, coo_upd coo bl1, p, maxn, rp, cp, vp, hi, mid).  (* t'3 = coo_less(p,hi,mid) *)
      { simpl; lia. }
    simpl coo_entries.
    forward_if (EX bl2: list (Z*Z*ftype Tdouble),
      PROP (perm_within lo (hi+1) bl bl2;
            coord_le (Znth lo bl2) (Znth mid bl2); coord_le (Znth mid bl2) (Znth hi bl2))
      LOCAL (temp _mid (Vint (Int.repr mid)); temp _lo (Vint (Int.repr lo));
             temp _hi (Vint (Int.repr hi)); temp _p p)
      SEP (coo_rep' sh (coo_upd coo bl2) maxn rp cp vp p)).
    { apply typed_true_of_bool, coord_less_true in H10. destruct H10 as [H10 _].
      forward_call (sh, coo_upd coo bl1, p, maxn, rp, cp, vp, mid, hi).  (* swap(p,mid,hi) *)
        { simpl; split; auto; lia. }
      after_swap coo.
      set (bl1' := swap_list mid hi bl1).
      assert (Hperm1': perm_within lo (hi+1) bl1 bl1') by (apply perm_within_swap; lia).
      assert (Hlen1' := perm_within_Zlength _ _ _ _ Hperm1').
      assert (WF1': coo_matrix_wellformed (coo_upd coo bl1'))
        by (apply coo_upd_wellformed; eauto using Permutation_trans, perm_within_Permutation).
      assert (Hm1: Znth mid bl1' = Znth hi bl1) by (apply Znth_swap_list_a; lia).
      assert (Hh1: Znth hi bl1' = Znth mid bl1) by (apply Znth_swap_list_b; lia).
      forward_call (sh, coo_upd coo bl1', p, maxn, rp, cp, vp, mid, lo).  (* t'2 = coo_less(p,mid,lo) *)
        { simpl; lia. }
      simpl coo_entries.
      forward_if.
      - apply typed_true_of_bool, coord_less_true in H11. destruct H11 as [H11 _].
        forward_call (sh, coo_upd coo bl1', p, maxn, rp, cp, vp, mid, lo).  (* swap(p,mid,lo) *)
          { simpl; split; auto; lia. }
        after_swap coo.
        Exists (swap_list mid lo bl1').
        entailer!!.
        rewrite Znth_swap_list_a, Znth_swap_list_b, Znth_swap_list_other by lia.
        split3; auto.
        + apply (perm_within_trans' _ _ _ bl1'); [ | apply perm_within_swap; lia].
          apply (perm_within_trans' _ _ _ bl1); auto.
        + rewrite Hh1.
          destruct (zeq lo mid).
          * subst mid. rewrite Hm1. auto.
          * unfold bl1'. rewrite (Znth_swap_list_other mid hi lo) by lia. auto.
      - apply typed_false_of_bool, coord_less_false in H11.
        forward.
        Exists bl1'.
        entailer!!.
        apply (perm_within_trans' _ _ _ bl1); auto.
    }
    { apply typed_false_of_bool, coord_less_false in H10.
      forward.
      Exists bl1. entailer!!.
    }
    Intros bl2.
    assert (Hlen2 := perm_within_Zlength _ _ _ _ H10).
    assert (WF2: coo_matrix_wellformed (coo_upd coo bl2))
      by (apply coo_upd_wellformed; eauto using Permutation_trans, perm_within_Permutation).
    assert (exists pv, pv = Znth mid bl2) as [pv Hpv] by eauto.
    rewrite <- Hpv in H11, H12.
    forward.  (* left = lo + 1 *)
    forward.  (* right = hi - 1 *)
    (* the partition loop *)
    forward_loop
     (EX left: Z, EX right: Z, EX mid': Z, EX bl3: list (Z*Z*ftype Tdouble),
       PROP (lo < left <= right + 1; right < hi; lo <= mid' < hi;
             perm_within lo (hi+1) bl bl3;
             Znth mid' bl3 = pv;
             forall i, lo <= i < left -> coord_le (Znth i bl3) pv;
             forall i, right < i <= hi -> coord_le pv (Znth i bl3))
       LOCAL (temp _left (Vint (Int.repr left)); temp _right (Vint (Int.repr right));
              temp _mid (Vint (Int.repr mid')); temp _lo (Vint (Int.repr lo));
              temp _hi (Vint (Int.repr hi)); temp _p p)
       SEP (coo_rep' sh (coo_upd coo bl3) maxn rp cp vp p))
     continue:
     (EX left: Z, EX right: Z, EX mid': Z, EX bl3: list (Z*Z*ftype Tdouble),
       PROP (lo < left <= right + 2; lo <= right < hi; left <= hi; lo <= mid' < hi;
             perm_within lo (hi+1) bl bl3;
             Znth mid' bl3 = pv;
             forall i, lo <= i < left -> coord_le (Znth i bl3) pv;
             forall i, right < i <= hi -> coord_le pv (Znth i bl3))
       LOCAL (temp _left (Vint (Int.repr left)); temp _right (Vint (Int.repr right));
              temp _mid (Vint (Int.repr mid')); temp _lo (Vint (Int.repr lo));
              temp _hi (Vint (Int.repr hi)); temp _p p)
       SEP (coo_rep' sh (coo_upd coo bl3) maxn rp cp vp p))
     break:
     (EX left: Z, EX right: Z, EX bl3: list (Z*Z*ftype Tdouble),
       PROP (lo < left; lo <= right < hi; right + 1 <= left <= right + 2; left <= hi;
             perm_within lo (hi+1) bl bl3;
             forall i, lo <= i < left -> coord_le (Znth i bl3) pv;
             forall i, right < i <= hi -> coord_le pv (Znth i bl3))
       LOCAL (temp _left (Vint (Int.repr left)); temp _right (Vint (Int.repr right));
              temp _lo (Vint (Int.repr lo)); temp _hi (Vint (Int.repr hi)); temp _p p)
       SEP (coo_rep' sh (coo_upd coo bl3) maxn rp cp vp p)).
    { (* precondition of the partition loop *)
      Exists (lo+1) (hi-1) mid bl2.
      entailer!!.
      split; intros i ?; [replace i with lo by lia | replace i with hi by lia]; auto.
    }
    { (* body of the partition loop *)
      Intros left right mid' bl3.
      assert (Hlen3 := perm_within_Zlength _ _ _ _ H16).
      assert (WF3: coo_matrix_wellformed (coo_upd coo bl3))
        by (apply coo_upd_wellformed; eauto using Permutation_trans, perm_within_Permutation).
      (* while (coo_less(p,left,mid)) left++; *)
      forward_loop
       (EX left': Z,
         PROP (lo < left' <= right + 1;
               forall i, lo <= i < left' -> coord_le (Znth i bl3) pv)
         LOCAL (temp _left (Vint (Int.repr left')); temp _right (Vint (Int.repr right));
                temp _mid (Vint (Int.repr mid')); temp _lo (Vint (Int.repr lo));
                temp _hi (Vint (Int.repr hi)); temp _p p)
         SEP (coo_rep' sh (coo_upd coo bl3) maxn rp cp vp p))
       break:
       (EX left': Z,
         PROP (lo < left' <= right + 1;
               forall i, lo <= i < left' -> coord_le (Znth i bl3) pv;
               coord_le pv (Znth left' bl3))
         LOCAL (temp _left (Vint (Int.repr left')); temp _right (Vint (Int.repr right));
                temp _mid (Vint (Int.repr mid')); temp _lo (Vint (Int.repr lo));
                temp _hi (Vint (Int.repr hi)); temp _p p)
         SEP (coo_rep' sh (coo_upd coo bl3) maxn rp cp vp p)).
      { Exists left. entailer!!. }
      { clear left H13 H18. Intros left.
        forward_call (sh, coo_upd coo bl3, p, maxn, rp, cp, vp, left, mid').  (* t'4 = coo_less(p,left,mid) *)
          { simpl; lia. }
        simpl coo_entries.
        rewrite H17.
        forward_if.
        - apply typed_true_of_bool, coord_less_true in H20. destruct H20 as [? H20].
          forward.
          Exists (left+1).
          entailer!!.
          split.
          + assert (left <> right + 1); [ | lia].
            intro; subst left. apply H20. apply H19; lia.
          + intros i ?. destruct (zeq i left); [subst; auto | apply H18; lia].
        - apply typed_false_of_bool, coord_less_false in H20.
          forward.
          Exists left. entailer!!.
      }
      clear left H13 H18. Intros left.
      (* while (coo_less(p,mid,right)) right--; *)
      forward_loop
       (EX right': Z,
         PROP (lo <= right' < hi; left <= right' + 1;
               forall i, right' < i <= hi -> coord_le pv (Znth i bl3))
         LOCAL (temp _left (Vint (Int.repr left)); temp _right (Vint (Int.repr right'));
                temp _mid (Vint (Int.repr mid')); temp _lo (Vint (Int.repr lo));
                temp _hi (Vint (Int.repr hi)); temp _p p)
         SEP (coo_rep' sh (coo_upd coo bl3) maxn rp cp vp p))
       break:
       (EX right': Z,
         PROP (lo <= right' < hi; left <= right' + 1;
               forall i, right' < i <= hi -> coord_le pv (Znth i bl3);
               coord_le (Znth right' bl3) pv)
         LOCAL (temp _left (Vint (Int.repr left)); temp _right (Vint (Int.repr right'));
                temp _mid (Vint (Int.repr mid')); temp _lo (Vint (Int.repr lo));
                temp _hi (Vint (Int.repr hi)); temp _p p)
         SEP (coo_rep' sh (coo_upd coo bl3) maxn rp cp vp p)).
      { Exists right. entailer!!. }
      { Intros right'.
        forward_call (sh, coo_upd coo bl3, p, maxn, rp, cp, vp, mid', right').  (* t'5 = coo_less(p,mid,right) *)
          { simpl; lia. }
        simpl coo_entries.
        rewrite H17.
        forward_if.
        - apply typed_true_of_bool, coord_less_true in H24. destruct H24 as [? H24].
          forward.
          Exists (right'-1).
          entailer!!.
          assert (right' <> left - 1). {
            intro; subst right'. apply H24. apply H18; lia.
          }
          split3; [lia | lia | ].
          intros i ?. destruct (zeq i right'); [subst; auto | apply H23; lia].
        - apply typed_false_of_bool, coord_less_false in H24.
          forward.
          Exists right'. entailer!!.
      }
      Intros right'.
      forward_if.
      - (* left < right: swap and advance *)
        forward_call (sh, coo_upd coo bl3, p, maxn, rp, cp, vp, left, right').  (* swap(p,left,right) *)
          { simpl; split; auto; lia. }
        after_swap coo.
        set (bl4 := swap_list left right' bl3).
        assert (Hl4: Znth left bl4 = Znth right' bl3) by (apply Znth_swap_list_a; lia).
        assert (Hr4: Znth right' bl4 = Znth left bl3) by (apply Znth_swap_list_b; lia).
        assert (Ho4: forall i, i <> left -> i <> right' -> Znth i bl4 = Znth i bl3)
          by (intros; apply Znth_swap_list_other; auto).
        assert (Hperm4: perm_within lo (hi+1) bl bl4)
          by (apply (perm_within_trans' _ _ _ bl3); auto; apply perm_within_swap; lia).
        clearbody bl4.
        forward_if (EX mid'': Z,
          PROP (lo <= mid'' < hi; Znth mid'' bl4 = pv)
          LOCAL (temp _left (Vint (Int.repr left)); temp _right (Vint (Int.repr right'));
                 temp _mid (Vint (Int.repr mid'')); temp _lo (Vint (Int.repr lo));
                 temp _hi (Vint (Int.repr hi)); temp _p p)
          SEP (coo_rep' sh (coo_upd coo bl4) maxn rp cp vp p)).
        + forward. Exists right'. entailer!!; try (rewrite Hr4; auto).
        + forward_if.
          * forward. Exists left. entailer!!; try (rewrite Hl4; auto).
          * forward. Exists mid'. entailer!!; try (rewrite Ho4; auto).
        + Intros mid''.
          forward.
          forward.
          Exists (left+1) (right'-1) mid'' bl4.
          entailer!!.
          split; intros i ?.
          * destruct (zeq i left); [subst; rewrite Hl4; auto | ].
            rewrite Ho4 by lia. apply H18; lia.
          * destruct (zeq i right'); [subst; rewrite Hr4; auto | ].
            rewrite Ho4 by lia. apply H23; lia.
      - forward_if.
        + (* left == right *)
          forward.
          forward.
          forward.
          Exists (left+1) (right'-1) bl3.
          entailer!!.
          split; intros i ?.
          * destruct (zeq i right'); [subst; auto | apply H18; lia].
          * destruct (zeq i right'); [subst; auto | apply H23; lia].
        + forward.
          Exists left right' mid' bl3.
          entailer!!.
    }
    { (* the do-while test *)
      Intros left right mid' bl3.
      forward_if.
      - forward. Exists left right mid' bl3. entailer!!.
      - forward. Exists left right bl3. entailer!!.
    }
    Intros left right bl3.
    assert (Hlen3 := perm_within_Zlength _ _ _ _ H17).
    assert (WF3: coo_matrix_wellformed (coo_upd coo bl3))
      by (apply coo_upd_wellformed; eauto using Permutation_trans, perm_within_Permutation).
    forward_if.
    { (* recursively sort [left,hi], continue with [lo,right] *)
      forward_call (sh, coo_upd coo bl3, p, maxn, rp, cp, vp, left, hi-left+1).
        { simpl; lia. }
      Intros coo4.
      simpl coo_entries in *.
      destruct (qs_call_post coo bl3 coo4 left (hi-left+1)) as [Hc4 Hperm4]; auto; try lia.
      rewrite Hc4. clear Hc4.
      replace (left + (hi - left + 1)) with (hi + 1) in * by lia.
      set (bl4 := coo_entries coo4) in *. clearbody bl4.
      assert (Hsort4 := sorted_sublist_pointwise bl4 left (hi+1) ltac:(lia)
                            ltac:(pose proof (perm_within_Zlength _ _ _ _ Hperm4); lia) H22).
      assert (P34: perm_within lo (hi+1) bl bl4)
        by (apply (perm_within_trans lo (hi+1) left (hi+1) _ bl3); auto; lia).
      assert (P04: perm_within base (base+n) (coo_entries coo) bl4)
        by (apply (perm_within_trans base (base+n) lo (hi+1) _ bl); auto; lia).
      assert (QL: qs_left base n lo bl4) by (eapply qs_left_perm; eauto; lia).
      assert (QR: qs_right base n hi bl4) by (eapply qs_right_perm; eauto; lia).
      assert (F1: forall i, lo <= i < left -> coord_le (Znth i bl4) pv)
        by (intros; rewrite (perm_within_outside _ _ _ _ i Hperm4) by lia; auto).
      assert (F2: forall i, right < i <= hi -> coord_le pv (Znth i bl4)). {
        intros.
        apply (perm_within_range left (hi+1) bl3 bl4 (coord_le pv) (right+1) (hi+1)); auto; try lia.
        intros; apply H19; lia.
      }
      assert (QR': qs_right base n right bl4). {
        apply (qs_step_right base n lo hi left right pv); auto; try lia.
        intros; apply Hsort4; lia.
      }
      forward.
      Exists (lo, right, bl4).
      entailer!!.
      - lia.
      - apply derives_refl.
    }
    { (* recursively sort [lo,right], continue with [left,hi] *)
      forward_call (sh, coo_upd coo bl3, p, maxn, rp, cp, vp, lo, right-lo+1).
        { simpl; lia. }
      Intros coo4.
      simpl coo_entries in *.
      destruct (qs_call_post coo bl3 coo4 lo (right-lo+1)) as [Hc4 Hperm4]; auto; try lia.
      rewrite Hc4. clear Hc4.
      replace (lo + (right - lo + 1)) with (right + 1) in * by lia.
      set (bl4 := coo_entries coo4) in *. clearbody bl4.
      assert (Hsort4 := sorted_sublist_pointwise bl4 lo (right+1) ltac:(lia)
                            ltac:(pose proof (perm_within_Zlength _ _ _ _ Hperm4); lia) H22).
      assert (P34: perm_within lo (hi+1) bl bl4)
        by (apply (perm_within_trans lo (hi+1) lo (right+1) _ bl3); auto; lia).
      assert (P04: perm_within base (base+n) (coo_entries coo) bl4)
        by (apply (perm_within_trans base (base+n) lo (hi+1) _ bl); auto; lia).
      assert (QL: qs_left base n lo bl4) by (eapply qs_left_perm; eauto; lia).
      assert (QR: qs_right base n hi bl4) by (eapply qs_right_perm; eauto; lia).
      assert (F1: forall i, lo <= i < left -> coord_le (Znth i bl4) pv). {
        intros.
        apply (perm_within_range lo (right+1) bl3 bl4 (fun x => coord_le x pv) lo left); auto; try lia.
      }
      assert (F2: forall i, right < i <= hi -> coord_le pv (Znth i bl4))
        by (intros; rewrite (perm_within_outside _ _ _ _ i Hperm4) by lia; auto).
      assert (QL': qs_left base n left bl4). {
        apply (qs_step_left base n lo hi left right pv); auto; try lia.
        intros; apply Hsort4; lia.
      }
      forward.
      Exists (left, hi, bl4).
      entailer!!.
      - lia.
      - apply derives_refl.
    }
  + assert (Hlen := perm_within_Zlength _ _ _ _ H5).
    forward.
    Exists (coo_upd coo bl).
    entailer!!.
    simpl coo_entries.
    split; [unfold coo_matrix_equiv; simpl; split3; auto; eapply perm_within_Permutation; eauto | ].
    split; [ | split].
    * apply (qs_done base n lo hi bl); auto; lia.
    * eapply perm_within_prefix; eauto; lia.
    * eapply perm_within_suffix; eauto; lia.
Qed.

(** * Verification of [swap] *)

Lemma swap_list_map_app: forall {A B} {IA: Inhabitant A} {IB: Inhabitant B}
   (f: A -> B) a b (l: list A) (u: list B),
  0 <= a < Zlength l -> 0 <= b < Zlength l ->
  upd_Znth b (upd_Znth a (map f l ++ u) (f (Znth b l))) (f (Znth a l)) =
  map f (swap_list a b l) ++ u.
Proof.
intros.
apply Znth_eq_ext. rewrite Zlength_app, Zlength_map, Zlength_swap_list. list_solve.
intros i Hi. autorewrite with sublist in Hi.
destruct (zeq i b).
- subst. rewrite upd_Znth_same by (rewrite ?Zlength_upd_Znth, Zlength_app, Zlength_map; lia).
  rewrite app_Znth1, Znth_map, Znth_swap_list_b by (rewrite ?Zlength_map, ?Zlength_swap_list; lia). auto.
- rewrite Znth_upd_Znth_diff by auto.
  destruct (zeq i a).
  + subst. rewrite upd_Znth_same by (rewrite Zlength_app, Zlength_map; lia).
    rewrite app_Znth1, Znth_map, Znth_swap_list_a by (rewrite ?Zlength_map, ?Zlength_swap_list; lia). auto.
  + rewrite Znth_upd_Znth_diff by auto.
    destruct (zlt i (Zlength l)).
    * rewrite !app_Znth1, !Znth_map, Znth_swap_list_other by (rewrite ?Zlength_map, ?Zlength_swap_list; lia).
      auto.
    * rewrite !app_Znth2 by (rewrite ?Zlength_map, ?Zlength_swap_list; lia).
      rewrite !Zlength_map, Zlength_swap_list. auto.
Qed.

Lemma body_swap: semax_body Vprog Gprog f_swap swap_spec.
Proof.
start_function.
unfold coo_rep'. Intros.
set (el := coo_entries coo) in *.
forward.
forward.  (* i = p->row_ind[a] *)
  { rewrite Znth_app1, Znth_map by list_solve. entailer!!. }
rewrite Znth_app1, Znth_map by list_solve.
forward.
forward.  (* j = p->col_ind[a] *)
  { rewrite Znth_app1, Znth_map by list_solve. entailer!!. }
rewrite Znth_app1, Znth_map by list_solve.
forward.
forward.  (* x = p->val[a] *)
  { change float with (ftype Tdouble) in *. rewrite Znth_app1, Znth_map by list_solve. entailer!!. }
change float with (ftype Tdouble) in *.
rewrite Znth_app1, Znth_map by list_solve.
forward.
forward.
forward.  (* p->row_ind[b] *)
  { rewrite Znth_app1, Znth_map by list_solve. entailer!!. }
rewrite Znth_app1, Znth_map by list_solve.
forward.  (* p->row_ind[a] = p->row_ind[b] *)
forward.
forward.
forward.  (* p->col_ind[b] *)
  { rewrite Znth_app1, Znth_map by list_solve. entailer!!. }
rewrite Znth_app1, Znth_map by list_solve.
forward.  (* p->col_ind[a] = p->col_ind[b] *)
forward.
forward.
forward.  (* p->val[b] *)
  { change float with (ftype Tdouble) in *. rewrite Znth_app1, Znth_map by list_solve. entailer!!. }
change float with (ftype Tdouble) in *.
rewrite Znth_app1, Znth_map by list_solve.
forward.  (* p->val[a] = p->val[b] *)
forward.
forward.  (* p->row_ind[b] = i *)
forward.
forward.  (* p->col_ind[b] = j *)
forward.
forward.  (* p->val[b] = x *)
Exists (coo_upd coo (swap_list a b el)).
entailer!!.
unfold coo_rep'.
simpl coo_entries. rewrite Zlength_swap_list.
rewrite <- !(swap_list_map_app _ a b el) by lia.
entailer!!.
apply coo_upd_wellformed; auto.
apply Permutation_swap_list; auto.
Qed.

(** * Verification of [csr_find] and [add_to_csr_matrix] *)

Lemma csr_rows_eq: forall {t} (csr: csr_matrix t), csr_rows csr = Zlength (csr_row_ptr csr) - 1.
Proof. destruct csr; reflexivity. Qed.

(** Facts about row [r] of a well-formed CSR matrix: its bounds, and that the
  column indices in it are strictly increasing and within [0, csr_cols). *)
Lemma csr_row_facts: forall {t} (csr: csr_matrix t) r,
  csr_matrix_wellformed csr -> 0 <= r < csr_rows csr ->
  0 <= Znth r (csr_row_ptr csr) <= Znth (r+1) (csr_row_ptr csr) /\
  Znth (r+1) (csr_row_ptr csr) <= Zlength (csr_col_ind csr) /\
  Znth (r+1) (csr_row_ptr csr) <= Int.max_unsigned /\
  (forall a b, Znth r (csr_row_ptr csr) <= a < b /\ b < Znth (r+1) (csr_row_ptr csr) ->
       Znth a (csr_col_ind csr) < Znth b (csr_col_ind csr)) /\
  (forall a, Znth r (csr_row_ptr csr) <= a < Znth (r+1) (csr_row_ptr csr) ->
       0 <= Znth a (csr_col_ind csr) < csr_cols csr).
Proof.
intros.
pose proof (csr_rows_eq csr).
destruct H.
set (R := csr_row_ptr csr) in *.
set (C := csr_col_ind csr) in *.
pose proof (rowptr_sorted_e R CSR_wf_sorted r (r+1) ltac:(lia)).
pose proof (rowptr_sorted_e R CSR_wf_sorted (r+1) (csr_rows csr) ltac:(lia)).
specialize (CSR_wf_rowsorted r H0).
set (lo := Znth r R) in *. set (hi := Znth (r+1) R) in *.
set (L := -1 :: sublist lo hi C ++ [csr_cols csr]) in CSR_wf_rowsorted.
assert (HL: Zlength L = hi - lo + 2) by (subst L; list_solve).
assert (HLa: forall a, lo <= a < hi -> Znth (a-lo+1) L = Znth a C)
  by (intros; subst L; list_solve).
assert (HL0: Znth 0 L = -1) by (subst L; list_solve).
assert (HLe: Znth (hi-lo+1) L = csr_cols csr) by (subst L; list_solve).
pose proof (sorted_e _ CSR_wf_rowsorted) as SL.
split3; [lia | lia | split3]; [lia | | ].
- intros a b Hab.
  rewrite <- (HLa a), <- (HLa b) by lia.
  apply SL; lia.
- intros a Ha. rewrite <- (HLa a) by lia.
  split.
  + pose proof (SL 0 (a-lo+1) ltac:(lia) ltac:(lia)). lia.
  + rewrite <- HLe. apply SL; lia.
Qed.

Lemma divu2_repr: forall x, 0 <= x <= Int.max_unsigned ->
  Int.divu (Int.repr x) (Int.repr 2) = Int.repr (x / 2).
Proof.
intros. unfold Int.divu. rewrite !Int.unsigned_repr by rep_lia. reflexivity.
Qed.

Lemma body_csr_find: semax_body Vprog Gprog f_csr_find csr_find_spec.
Proof.
start_function.
unfold csr_rep'. Intros.
pose proof (csr_rows_eq csr) as HR.
destruct (csr_row_facts csr i H H0) as [Hlo [Hhi [Hhimax [Hsort Hcol]]]].
forward.  (* col_ind = m->col_ind *)
forward.  (* row_ptr = m->row_ptr *)
forward.  (* lo = row_ptr[i] *)
forward.  (* end = row_ptr[i+1] *)
forward.  (* hi = end *)
set (lo0 := Znth i (csr_row_ptr csr)) in *.
set (hi0 := Znth (i+1) (csr_row_ptr csr)) in *.
forward_while
 (EX lo: Z, EX hi: Z,
   PROP (lo0 <= lo <= hi; hi <= hi0;
         forall k, lo0 <= k < hi0 -> Znth k (csr_col_ind csr) = j -> lo <= k < hi)
   LOCAL (temp _lo (Vint (Int.repr lo)); temp _hi (Vint (Int.repr hi));
          temp _end (Vint (Int.repr hi0));
          temp _col_ind ci; temp _row_ptr rp; temp _j (Vint (Int.repr j)))
   SEP (data_at sh t_csr (v,(ci,(rp,(Vint (Int.repr (csr_rows csr)), Vint (Int.repr (csr_cols csr)))))) p;
        data_at sh (tarray tdouble (Zlength (csr_col_ind csr))) (map Vfloat (csr_vals csr)) v;
        data_at sh (tarray tuint (Zlength (csr_col_ind csr)))
          (map Vint (map Int.repr (csr_col_ind csr))) ci;
        data_at sh (tarray tuint (csr_rows csr + 1))
          (map Vint (map Int.repr (csr_row_ptr csr))) rp))%assert.
- Exists lo0 hi0. entailer!!.
- entailer!!.
- forward.  (* mid = lo + (hi-lo)/2 *)
  rewrite sub_repr, divu2_repr, add_repr by rep_lia.
  set (mid := lo + (hi - lo) / 2).
  assert (Hmid: lo <= mid < hi). {
    subst mid. pose proof (Z.div_pos (hi-lo) 2 ltac:(lia) ltac:(lia)).
    pose proof (Z.div_lt (hi-lo) 2 ltac:(lia) ltac:(lia)). lia.
  }
  clearbody mid.
  assert (Hc := Hcol mid ltac:(lia)).
  forward.  (* c = col_ind[mid] *)
  try rewrite !Znth_map by list_solve.
  forward_if.
  + (* c == j *)
    forward.
    Exists mid.
    unfold csr_rep'.
    entailer!!.
    left. split; [lia | ].
    apply repr_inj_unsigned; auto; rep_lia.
  + forward_if.
    * (* c < j *)
      forward.
      Exists (mid+1, hi).
      entailer!!.
      repeat (match goal with |- _ /\ _ => split; [lia | ] end).
      intros k ? ?.
      specialize (H6 k ltac:(auto) ltac:(auto)).
      assert (k <> mid) by (intro; subst; contradiction).
      destruct (zlt k mid); [ | lia].
      pose proof (Hsort k mid ltac:(lia)). lia.
    * (* c > j *)
      forward.
      Exists (lo, mid).
      entailer!!.
      repeat (match goal with |- _ /\ _ => split; [lia | ] end).
      intros k ? ?.
      specialize (H6 k ltac:(auto) ltac:(auto)).
      assert (k <> mid) by (intro; subst; contradiction).
      destruct (zlt mid k); [ | lia].
      pose proof (Hsort mid k ltac:(lia)). lia.
- forward.  (* return end *)
  Exists hi0.
  unfold csr_rep'.
  entailer!!.
  right. split; auto.
  intros k ? ?.
  specialize (H6 k ltac:(auto) ltac:(auto)). lia.
Qed.

Lemma body_add_to_csr_matrix: semax_body Vprog Gprog f_add_to_csr_matrix add_to_csr_matrix_spec.
Proof.
start_function.
rename H4 into Hgraph.
forward_call (sh, csr, p, v, ci, rp, i, j).  (* k = csr_find(m,i,j) *)
Intros k.
pose proof (csr_rows_eq csr) as HR.
destruct (csr_row_facts csr i H H0) as [Hlo [Hhi [Hhimax [Hsort Hcol]]]].
assert (Hk: Znth i (csr_row_ptr csr) <= k <= Znth (i+1) (csr_row_ptr csr))
  by (destruct H4 as [[? ?] | [? ?]]; lia).
assert (Hvals: Zlength (csr_vals csr) = Zlength (csr_col_ind csr)) by (destruct H; auto).
unfold csr_rep'. Intros.
forward.  (* t'2 = m->row_ptr *)
forward.  (* t'3 = row_ptr[i+1] *)
forward_if.
- (* found *)
  assert (Hk': k < Znth (i+1) (csr_row_ptr csr)) by (destruct H4 as [[? ?] | [? ?]]; lia).
  forward.
  forward.
  forward.  (* val[k] *)
  forward.  (* val[k] += x *)
  Exists k.
  unfold csr_add_at. rewrite if_true by auto.
  entailer!!.
  unfold csr_rep'.
  rewrite !csr_rows_eq. simpl csr_row_ptr.
  change float with (ftype Tdouble) in *. rewrite Znth_map by lia. simpl force_val.
  change (Float.add ?a ?b) with (BPLUS a b).
  first [rewrite upd_Znth_map | rewrite <- upd_Znth_map].
  cancel.
- (* not found *)
  forward.
  Exists k.
  unfold csr_add_at. rewrite if_false by lia.
  entailer!!.
  unfold csr_rep'.
  entailer!!.
Qed.

(** * [csr_matrix_norm2] *)

(** [norm2] as a left fold over the vector, with an arbitrary starting accumulator,
  so that it can be split row by row. *)
Section CSR_Norm2.
Context {NAN: FPCore.Nans} {t: type}.

Let norm2_step := fun (s x: ftype t) => BFMA x x s.

Lemma norm2_fold_left: forall (l: list (ftype t)),
  norm2 l = fold_left norm2_step l (Zconst t 0).
Proof.
intros. unfold norm2, dotprod. generalize (Zconst t 0).
induction l; simpl; intros; auto.
Qed.

(** Summing the squares of a row's stored values gives the same result (up to [feq])
  as summing the squares of the whole dense row: each zero adds [BFMA 0 0 s], which is [feq] to [s]. *)
Lemma csr_row_rep_norm2: forall cols vals col_ind (row: list (ftype t)),
  csr_row_rep cols vals col_ind row ->
  forall a a', feq a a' ->
  feq (fold_left norm2_step vals a) (fold_left norm2_step row a').
Proof.
induction 1; simpl; intros; auto.
- apply IHcsr_row_rep.
  etransitivity; [eassumption | ].
  symmetry. apply BFMA_zero1, strict_feq_i, finite_0.
- apply IHcsr_row_rep. unfold norm2_step. apply BFMA_mor; auto; reflexivity.
Qed.

(** The stored values of rows [0..rows), in order, are [val[row_ptr[0] .. row_ptr[rows])]. *)
Lemma csr_norm2_correct: forall (csr: csr_matrix t) (m: matrix t),
  csr_to_matrix csr m ->
  feq (norm2 (sublist (Znth 0 (csr_row_ptr csr)) (Znth (Zlength m) (csr_row_ptr csr)) (csr_vals csr)))
      (norm2 (concat m)).
Proof.
intros csr m H.
destruct H as [Hrp [Hvals [_ [Hsort Hrows]]]].
rewrite !norm2_fold_left.
assert (Hk: forall k, 0 <= k <= Zlength m -> forall a a', feq a a' ->
   feq (fold_left norm2_step (sublist (Znth 0 (csr_row_ptr csr)) (Znth k (csr_row_ptr csr)) (csr_vals csr)) a)
       (fold_left norm2_step (concat (sublist 0 k m)) a')). {
  intros k [Hk0 Hkn]. revert Hkn. pattern k. apply Wf_Z.natlike_ind; auto; clear k Hk0.
  - intros _ a a' Ha. rewrite !sublist_nil. simpl. auto.
  - intros k Hk0 IH Hkn a a' Ha. unfold Z.succ in *.
    pose proof (rowptr_sorted_e _ Hsort 0 k ltac:(lia)).
    pose proof (rowptr_sorted_e _ Hsort k (k+1) ltac:(lia)).
    pose proof (rowptr_sorted_e _ Hsort (k+1) (Zlength m) ltac:(lia)).
    rewrite (sublist_split (Znth 0 (csr_row_ptr csr)) (Znth k (csr_row_ptr csr))) by lia.
    rewrite (sublist_split 0 k (k+1)) by lia.
    rewrite sublist_len_1 by lia.
    rewrite concat_app, !fold_left_app. simpl. rewrite app_nil_r.
    apply (csr_row_rep_norm2 _ _ _ _ (Hrows k ltac:(lia))).
    apply IH; auto. lia.
}
rewrite <- (sublist_same 0 (Zlength m) m) at 2 by auto.
apply Hk; auto. split; [ apply Zlength_nonneg | lia].
Qed.

End CSR_Norm2.

(** [data_norm2_spec] comes from [spec_densemat], whose [data_at]s use
  [spec_densemat.CompSpecs]; these instances let [forward_call] convert. *)
#[local] Instance change_composite_env_densemat :
  change_composite_env spec_densemat.CompSpecs CompSpecs.
Proof. make_cs_preserve spec_densemat.CompSpecs CompSpecs. Defined.

#[local] Instance change_composite_env_densemat' :
  change_composite_env CompSpecs spec_densemat.CompSpecs.
Proof. make_cs_preserve CompSpecs spec_densemat.CompSpecs. Defined.

(** An array of doubles means the same under either [CompSpecs]. *)
Lemma data_at_tdouble_densemat: forall sh n vl p,
  @data_at spec_densemat.CompSpecs sh (tarray tdouble n) vl p =
  @data_at CompSpecs sh (tarray tdouble n) vl p.
Proof.
intros.
pose proof (@data_at_change_composite spec_densemat.CompSpecs CompSpecs _
              sh (tarray tdouble n) vl vl (JMeq_refl _) eq_refl).
rewrite H. reflexivity.
Qed.

Lemma body_csr_matrix_norm2: semax_body Vprog Gprog f_csr_matrix_norm2 csr_matrix_norm2_spec.
Proof.
start_function.
unfold csr_rep'. Intros.
pose proof (csr_rows_eq csr) as HR.
inversion_clear H as [Hr Hc Hvc Hvr Hsort _].
forward.  (* val = m->val *)
forward.  (* row_ptr = m->row_ptr *)
forward.  (* rows = m->rows *)
forward.  (* lo = row_ptr[0] *)
forward.  (* hi = row_ptr[rows] *)
set (lo := Znth 0 (csr_row_ptr csr)) in *.
set (hi := Znth (csr_rows csr) (csr_row_ptr csr)) in *.
set (N := Zlength (csr_col_ind csr)) in *.
pose proof (rowptr_sorted_e _ Hsort 0 (csr_rows csr) ltac:(lia)) as Hlh.
fold lo hi in Hlh.
(* split the val array at lo *)
assert_PROP (field_compatible (tarray tdouble N) [] v) by entailer!.
assert (Hsplit: csr_vals csr = sublist 0 lo (csr_vals csr) ++ sublist lo N (csr_vals csr))
  by (rewrite <- sublist_split by lia; rewrite sublist_same by lia; auto).
replace (map Vfloat (csr_vals csr))
  with (map Vfloat (sublist 0 lo (csr_vals csr)) ++ map Vfloat (sublist lo N (csr_vals csr)))
  by (rewrite <- map_app; f_equal; symmetry; exact Hsplit).
rewrite (split2_data_at_Tarray_app lo N) by list_solve.
(* [data_norm2_spec] quantifies over [list (ftype the_type)], so state the length there;
  [the_type] is [Tdouble], but [lia] treats [Zlength] at different types as different atoms. *)
assert (Hlen: @Zlength (ftype spec_densemat.the_type) (sublist lo N (csr_vals csr)) = N - lo).
{ assert (Hl: Zlength (sublist lo N (csr_vals csr)) = N - lo) by (rewrite Zlength_sublist; lia).
  exact Hl. }
forward_call (sh, sublist lo N (csr_vals csr), field_address0 (tarray tdouble N) (SUB lo) v).
- (* arguments: val + lo, (int)(hi - lo) *)
  entailer!!. rewrite Hlen. simpl.
  rewrite field_address0_offset by auto with field_compatible.
  simpl. rewrite Z.add_0_l, <- Hvr, Hvc. reflexivity.
- change spec_densemat.the_ctype with tdouble.
  rewrite Hlen.
  change (map spec_densemat.val_of_float (sublist lo N (csr_vals csr)))
    with (map Vfloat (sublist lo N (csr_vals csr))).
  cancel.
- change spec_densemat.the_ctype with tdouble.
  rewrite Hlen.
  change (map spec_densemat.val_of_float (sublist lo N (csr_vals csr)))
    with (map Vfloat (sublist lo N (csr_vals csr))).
  change (spec_densemat.val_of_float (norm2 (sublist lo N (csr_vals csr))))
    with (Vfloat (norm2 (sublist lo N (csr_vals csr)))).
  (* rejoin the val array *)
  rewrite data_at_tdouble_densemat.
  gather_SEP (data_at sh (tarray tdouble lo) _ v) (data_at sh (tarray tdouble (N - lo)) _ _).
  rewrite <- (split2_data_at_Tarray_app lo N) by list_solve.
  rewrite <- map_app.
  assert (Hsplit': @app float (sublist 0 lo (csr_vals csr)) (sublist lo N (csr_vals csr)) = csr_vals csr)
    by (symmetry; exact Hsplit).
  rewrite Hsplit'.
  forward.  (* return r *)
  Exists (norm2 (sublist (Znth 0 (csr_row_ptr csr)) (Zlength (csr_col_ind csr)) (csr_vals csr))).
  entailer!!.
  + intros m Hm _.
    assert (Hm': Zlength m = csr_rows csr) by (destruct Hm; lia).
    pose proof (csr_norm2_correct csr m Hm) as Hn.
    rewrite Hm', <- Hvr, Hvc in Hn.
    exact Hn.
  + unfold csr_rep'. cancel.
Qed.
