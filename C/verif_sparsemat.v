Require Import VST.floyd.proofauto.
From VSTlib Require Import spec_malloc.
From LAProof.C Require Import verif_sparse.  (* for csr_row_facts *)
From LAProof.C Require Import sparsemat floatlib sparse_model spec_alloc spec_sparse spec_sparsemat.
From vcfloat Require Import FPStdCompCert FPStdLib.

Set Bullet Behavior "Strict Subproofs".

Open Scope logic.

Ltac change_compspecs_warning A cs cs' ::= idtac.

(** * Changing compspecs

  The [sparse] and [alloc] specs are stated with their own [CompSpecs]. *)

#[export] Instance change_composite_env_sparse :
  change_composite_env spec_sparse.CompSpecs CompSpecs.
Proof. make_cs_preserve spec_sparse.CompSpecs CompSpecs. Defined.

#[export] Instance change_composite_env_sparse' :
  change_composite_env CompSpecs spec_sparse.CompSpecs.
Proof. make_cs_preserve CompSpecs spec_sparse.CompSpecs. Defined.

#[export] Instance change_composite_env_alloc :
  change_composite_env spec_alloc.CompSpecs CompSpecs.
Proof. make_cs_preserve spec_alloc.CompSpecs CompSpecs. Defined.

#[export] Instance change_composite_env_alloc' :
  change_composite_env CompSpecs spec_alloc.CompSpecs.
Proof. make_cs_preserve CompSpecs spec_alloc.CompSpecs. Defined.

(** VST's [change_compspecs] does not handle VSTlib's [malloc_token]. *)
Lemma malloc_token_change_composite {cs_from cs_to} {CCE: change_composite_env cs_from cs_to}:
  forall sh t p, cs_preserve_type cs_from cs_to (coeq _ _) t = true ->
  @malloc_token cs_from _ sh t p = @malloc_token cs_to _ sh t p.
Proof.
intros. unfold malloc_token.
rewrite (@sizeof_change_composite cs_from cs_to _ t H).
f_equal. f_equal. apply prop_ext. apply field_compatible_change_composite; auto.
Qed.

(** [to_cs]: convert the [data_at]s and [malloc_token]s that come from [spec_sparse]
  (inside [coo_rep'], [csr_rep'], [coo_tokens], [csr_tokens]) to this module's [CompSpecs]. *)
Ltac to_cs :=
  repeat match goal with
  | |- context [@data_at spec_sparse.CompSpecs ?sh ?t ?v ?p] =>
      erewrite (@data_at_change_composite spec_sparse.CompSpecs CompSpecs _ sh t v);
        [ | apply JMeq_refl | reflexivity]
  | |- context [@malloc_token spec_sparse.CompSpecs ?M ?sh ?t ?p] =>
      rewrite (@malloc_token_change_composite spec_sparse.CompSpecs CompSpecs _ sh t p)
        by reflexivity
  | |- context [@data_at spec_alloc.CompSpecs ?sh ?t ?v ?p] =>
      erewrite (@data_at_change_composite spec_alloc.CompSpecs CompSpecs _ sh t v);
        [ | apply JMeq_refl | reflexivity]
  end.

(** [of_cs]: the converse, for re-establishing [spec_sparse] predicates. *)
Ltac of_cs :=
  repeat match goal with
  | |- context [@data_at CompSpecs ?sh ?t ?v ?p] =>
      lazymatch t with Tstruct _sparsemat_t _ => fail | _ =>
      erewrite (@data_at_change_composite CompSpecs spec_sparse.CompSpecs _ sh t v);
        [ | apply JMeq_refl | reflexivity] end
  | |- context [@malloc_token CompSpecs ?M ?sh ?t ?p] =>
      lazymatch t with Tstruct _sparsemat_t _ => fail | _ =>
      rewrite (@malloc_token_change_composite CompSpecs spec_sparse.CompSpecs _ sh t p)
        by reflexivity end
  end.

(** * Freeing *)

Lemma free_pre: forall t v p,
  malloc_token Ews t p * data_at Ews t v p
  |-- (if eq_dec p nullval then emp else malloc_token Ews t p * data_at_ Ews t p).
Proof.
intros. assert_PROP (isptr p) by entailer!.
rewrite if_false by (intro; subst; contradiction).
cancel.
Qed.

(** [free_it t p]: free the block [p] of type [t], given its token and contents. *)
Ltac free_it t p gv :=
  match goal with |- context [data_at Ews t ?v p] => sep_apply (free_pre t v p) end;
  forward_call (free_spec_sub t) (p, gv).

(** [isptr q] from a [field_compatible] fact about [q] *)
Ltac isptr_fc :=
  match goal with H: field_compatible _ _ ?q |- isptr ?q => destruct H as [? _]; auto end.

(** Contradictory branches of [if (sm->graph_fixed)] *)
Ltac if_contra :=
  match goal with
  | H: Int.repr 0 <> Int.repr 0 |- _ => contradiction H; reflexivity
  | H: Int.repr 1 = Int.repr 0 |- _ => discriminate H
  | H: Int.repr 0 <> Int.zero |- _ => contradiction H; reflexivity
  | H: Int.repr 1 = Int.zero |- _ => discriminate H
  end.

(** * The model *)

Lemma Zconst_zero: Zconst Tdouble 0 = Float.zero.
Proof. reflexivity. Qed.

Lemma map_const_Zrepeat {A B}: forall (c: B) (l: list A),
  map (fun _ => c) l = Zrepeat c (Zlength l).
Proof.
intros. unfold Zrepeat. rewrite Zlength_correct, Nat2Z.id.
induction l; simpl; congruence.
Qed.

Lemma coo_zero_wf: forall coo: coo_matrix Tdouble,
  coo_matrix_wellformed coo -> coo_matrix_wellformed (coo_zero coo).
Proof.
intros coo [? H]. split; simpl; auto.
rewrite Forall_forall in H |- *. intros e He.
apply in_map_iff in He. destruct He as [e' [<- He']]. apply H in He'. simpl; auto.
Qed.

Lemma csr_zero_wf: forall csr: csr_matrix Tdouble,
  csr_matrix_wellformed csr -> csr_matrix_wellformed (csr_zero csr).
Proof.
intros csr []. constructor; unfold csr_zero, csr_rows in *; simpl in *;
  try rewrite Zlength_Zrepeat by list_solve; auto.
Qed.

Lemma csr_add_at_shape: forall (csr: csr_matrix Tdouble) i k x,
  csr_cols (csr_add_at csr i k x) = csr_cols csr /\
  csr_col_ind (csr_add_at csr i k x) = csr_col_ind csr /\
  csr_row_ptr (csr_add_at csr i k x) = csr_row_ptr csr /\
  Zlength (csr_vals (csr_add_at csr i k x)) = Zlength (csr_vals csr).
Proof.
intros. unfold csr_add_at. destruct (zlt _ _); simpl; auto.
split3; auto. split; auto. list_solve.
Qed.

Lemma csr_add_at_wf: forall (csr: csr_matrix Tdouble) i k x,
  csr_matrix_wellformed csr -> csr_matrix_wellformed (csr_add_at csr i k x).
Proof.
intros. destruct (csr_add_at_shape csr i k x) as [Hc [Hci [Hrp Hv]]].
destruct H. constructor; unfold csr_rows in *; rewrite ?Hc, ?Hci, ?Hrp, ?Hv; auto.
Qed.

Lemma csr_tokens_add_at: forall sh (csr: csr_matrix Tdouble) i k x v ci rp q,
  csr_tokens sh (csr_add_at csr i k x) v ci rp q = csr_tokens sh csr v ci rp q.
Proof.
intros. destruct (csr_add_at_shape csr i k x) as [_ [Hci [Hrp _]]].
unfold csr_tokens, csr_rows. rewrite Hci, Hrp. auto.
Qed.

Lemma sparsemat_fixed_shape: forall s csr, sparsemat_fixed s csr ->
  sparsemat_rows s = csr_rows csr /\ sparsemat_cols s = csr_cols csr.
Proof.
intros [coo|csr'] csr H; simpl in *.
- destruct H as [? [? _]]; auto.
- subst; auto.
Qed.

Lemma sparsemat_fixed_matrix: forall s csr,
  sparsemat_fixed s csr -> csr_matrix_wellformed csr ->
  exists m, csr_to_matrix csr m /\ sparsemat_to_matrix s m.
Proof.
intros [coo|csr'] csr H WF; simpl in *.
- destruct H as [_ [_ [_ [m [? ?]]]]]. exists m; auto.
- subst. exists (build_csr_matrix csr'). split; apply build_csr_matrix_correct; auto.
Qed.

(** Looking up column [j] in one row of a CSR matrix *)
Lemma csr_row_rep_lookup {t}: forall cols (vals: list (ftype t)) col_ind row,
  csr_row_rep cols vals col_ind row ->
  forall j, 0 <= j < cols ->
  (forall k, 0 <= k < Zlength col_ind -> Znth k col_ind = j -> Znth j row = Znth k vals) /\
  ((forall k, 0 <= k < Zlength col_ind -> Znth k col_ind <> j) -> Znth j row = Zconst t 0).
Proof.
induction 1; intros j Hj.
- lia.
- pose proof (csr_row_rep_col_range _ _ _ _ H) as Hr.
  rewrite Zlength_map in Hr.
  destruct (zeq j 0).
  + subst j. split.
    * intros k Hk Hc. specialize (Hr k Hk). rewrite Znth_map in Hr by lia. lia.
    * intros _. rewrite Znth_0_cons. reflexivity.
  + destruct (IHcsr_row_rep (j-1) ltac:(lia)) as [IH1 IH2].
    rewrite Znth_pos_cons by lia.
    split.
    * intros k Hk Hc. apply IH1. list_solve. rewrite Znth_map by lia. lia.
    * intros Hn. apply IH2. intros k Hk. rewrite Zlength_map in Hk.
      rewrite Znth_map by lia. specialize (Hn k Hk). lia.
- pose proof (csr_row_rep_col_range _ _ _ _ H) as Hr.
  rewrite Zlength_map in Hr.
  destruct (zeq j 0).
  + subst j. split.
    * intros k Hk Hc. rewrite Zlength_cons in Hk. destruct (zeq k 0).
      -- subst k. rewrite !Znth_0_cons. reflexivity.
      -- rewrite Znth_pos_cons in Hc by lia.
         specialize (Hr (k-1) ltac:(lia)). rewrite Znth_map in Hr by lia. lia.
    * intros Hn. exfalso. apply (Hn 0). rewrite Zlength_cons; list_solve.
      rewrite Znth_0_cons. reflexivity.
  + destruct (IHcsr_row_rep (j-1) ltac:(lia)) as [IH1 IH2].
    rewrite Znth_pos_cons by lia. split.
    * intros k Hk Hc. rewrite Zlength_cons in Hk. destruct (zeq k 0).
      -- subst k. rewrite Znth_0_cons in Hc. lia.
      -- rewrite Znth_pos_cons by lia. rewrite Znth_pos_cons in Hc by lia.
         apply IH1. list_solve. rewrite Znth_map by lia. lia.
    * intros Hn. apply IH2. intros k Hk. rewrite Zlength_map in Hk.
      rewrite Znth_map by lia.
      specialize (Hn (k+1)). rewrite Zlength_cons in Hn.
      rewrite Znth_pos_cons in Hn by lia. rewrite Z.add_simpl_r in Hn.
      specialize (Hn ltac:(lia)). lia.
Qed.

Lemma nth_Znth': forall {A} {d: Inhabitant A} (l: list A) n,
  0 <= n -> nth (Z.to_nat n) l d = Znth n l.
Proof. intros. unfold Znth. rewrite if_false by lia. reflexivity. Qed.

(** What [sparsemat_get] returns: the entry found by [csr_find], or zero. *)
Lemma csr_lookup: forall (csr: csr_matrix Tdouble) m i j k,
  csr_matrix_wellformed csr -> csr_to_matrix csr m ->
  0 <= i < csr_rows csr -> 0 <= j < csr_cols csr ->
  csr_find_result csr i j k ->
  matrix_index m (Z.to_nat i) (Z.to_nat j) =
    if zlt k (Znth (i+1) (csr_row_ptr csr)) then Znth k (csr_vals csr) else Zconst Tdouble 0.
Proof.
intros csr m i j k WF CM Hi Hj FR.
destruct (csr_row_facts csr i WF Hi) as [Hlo [Hhi _]].
assert (Hrows := csr_to_matrix_rows _ _ CM).
assert (Hv: Zlength (csr_vals csr) = Zlength (csr_col_ind csr)) by (destruct WF; auto).
destruct CM as [_ [_ [_ [_ R]]]].
unfold matrix_rows in Hrows.
specialize (R i ltac:(lia)).
unfold matrix_index.
rewrite (nth_Znth' m) by lia.
rewrite (@nth_Znth' _ (zerof) (Znth i m)) by lia.
set (lo := Znth i (csr_row_ptr csr)) in *. set (hi := Znth (i+1) (csr_row_ptr csr)) in *.
destruct (csr_row_rep_lookup _ _ _ _ R j Hj) as [F N].
destruct FR as [[Hk Hc] | [Hk Hn]].
- rewrite if_true by lia.
  etransitivity; [apply (F (k-lo)); list_solve | list_solve].
- rewrite if_false by lia.
  apply (N: _ -> @Znth _ zerof j (@Znth _ nil i m) = _). intros k' Hk'. autorewrite with sublist in Hk'.
  rewrite Znth_sublist by lia. apply Hn. lia.
Qed.

(** * [sparsemat_malloc] *)

Lemma body_sparsemat_malloc: semax_body Vprog Gprog f_sparsemat_malloc sparsemat_malloc_spec.
Proof.
start_function.
forward_call (surely_malloc_spec_sub t_sparsemat) gv.
Intros h.
forward.  (* h->graph_fixed = 0; *)
forward_call (maxn, m, n, gv).  (* create_coo_matrix(maxn, m, n) *)
Intros vret. destruct vret as [[[q rp] cp] vp].
forward.  (* h->u.coo = ...; *)
forward.  (* return h; *)
unfold sparsemat_coo.
Exists h q maxn rp cp vp.
entailer!.
Qed.

(** * [sparsemat_free] *)

Lemma body_sparsemat_free: semax_body Vprog Gprog f_sparsemat_free sparsemat_free_spec.
Proof.
start_function.
destruct s as [coo | csr]; simpl sparsemat_rep.
- unfold sparsemat_coo. Intros q maxn rp cp vp.
  unfold coo_rep', coo_tokens. Intros.
  to_cs.
  assert_PROP (isptr q) as Hq by (entailer!; isptr_fc).
  forward.  (* t'1 = sm->graph_fixed *)
  forward_if (PROP () LOCAL (temp _sm p; gvars gv)
              SEP (data_at Ews t_sparsemat (Vint (Int.repr 0), inl q) p;
                   malloc_token Ews t_sparsemat p; mem_mgr gv)).
  + if_contra.
  + forward.  (* p = sm->u.coo *)
    all: try solve [entailer!; apply isptr_is_pointer_or_null; auto].
    forward.  (* t'4 = p->row_ind *)
    free_it (tarray tuint maxn) rp gv.
    forward.  (* t'3 = p->col_ind *)
    free_it (tarray tuint maxn) cp gv.
    forward.  (* t'2 = p->val *)
    free_it (tarray tdouble maxn) vp gv.
    free_it t_coo q gv.
    entailer!.
  + free_it t_sparsemat p gv.
    entailer!.
- unfold sparsemat_csr. Intros q v ci rp.
  unfold csr_rep', csr_tokens. Intros.
  to_cs.
  assert_PROP (isptr q) as Hq by (entailer!; isptr_fc).
  forward.  (* t'1 = sm->graph_fixed *)
  forward_if (PROP () LOCAL (temp _sm p; gvars gv)
              SEP (data_at Ews t_sparsemat (Vint (Int.repr 1), inr q) p;
                   malloc_token Ews t_sparsemat p; mem_mgr gv)).
  + forward.  (* q = sm->u.csr *)
    all: try solve [entailer!; apply isptr_is_pointer_or_null; auto].
    forward.  (* t'7 = q->val *)
    free_it (tarray tdouble (Zlength (csr_col_ind csr))) v gv.
    forward.  (* t'6 = q->col_ind *)
    free_it (tarray tuint (Zlength (csr_col_ind csr))) ci gv.
    forward.  (* t'5 = q->row_ptr *)
    free_it (tarray tuint (csr_rows csr + 1)) rp gv.
    free_it t_csr q gv.
    entailer!.
  + if_contra.
  + free_it t_sparsemat p gv.
    entailer!.
Qed.

(** * [sparsemat_addto] *)

Lemma body_sparsemat_addto: semax_body Vprog Gprog f_sparsemat_addto sparsemat_addto_spec.
Proof.
start_function.
destruct s as [coo | csr]; simpl sparsemat_rows in *; simpl sparsemat_cols in *;
  simpl sparsemat_rep.
- unfold sparsemat_coo. Intros q maxn rp cp vp.
  assert_PROP (isptr q) as Hq
    by (unfold coo_rep', coo_tokens; Intros; to_cs; entailer!; isptr_fc).
  forward.  (* t'1 = sm->graph_fixed *)
  forward_if.
  all: try if_contra.
  forward.  (* t'2 = sm->u.coo *)
  all: try solve [entailer!; apply isptr_is_pointer_or_null; auto].
  forward_call (sh, q, maxn, rp, cp, vp, i, j, x, coo).  (* add_to_coo_matrix *)
  Exists (inl (add_to_coo coo i j x) : sparsemat).
  entailer!.
  simpl sparsemat_rep. unfold sparsemat_coo. Exists q maxn rp cp vp.
  cancel.
- unfold sparsemat_csr. Intros q v ci rp.
  assert_PROP (isptr q) as Hq
    by (unfold csr_rep', csr_tokens; Intros; to_cs; entailer!; isptr_fc).
  forward.  (* t'1 = sm->graph_fixed *)
  forward_if.
  all: try if_contra.
  forward.  (* t'3 = sm->u.csr *)
  all: try solve [entailer!; apply isptr_is_pointer_or_null; auto].
  forward_call (sh, csr, q, v, ci, rp, i, j, x).  (* add_to_csr_matrix *)
  Intros k.
  Exists (inr (csr_add_at csr i k x) : sparsemat).
  destruct (csr_add_at_shape csr i k x) as [Hc [Hci [Hrp Hv]]].
  entailer!.
  { eexists; split; eauto. }
  simpl sparsemat_rep. unfold sparsemat_csr. Exists q v ci rp.
  rewrite csr_tokens_add_at.
  entailer!.
  split. apply csr_add_at_wf; auto.
  unfold csr_rows in *. rewrite Hc, Hrp. auto.
Qed.

(** * [sparsemat_fix_graph] *)

Lemma body_sparsemat_fix_graph: semax_body Vprog Gprog f_sparsemat_fix_graph sparsemat_fix_graph_spec.
Proof.
start_function.
destruct s as [coo | csr]; simpl sparsemat_rep.
- unfold sparsemat_coo. Intros q maxn rp cp vp.
  assert_PROP (isptr q /\ coo_matrix_wellformed coo /\
               Zlength (coo_entries coo) <= maxn <= Int.max_signed /\
               coo_rows coo < Int.max_signed /\ coo_cols coo < Int.max_signed) as Hq
    by (unfold coo_rep', coo_tokens; Intros; to_cs; entailer!; isptr_fc).
  destruct Hq as [Hq [WF [Hn [Hr Hc]]]].
  forward.  (* t'5 = sm->graph_fixed *)
  forward_if.
  all: try if_contra.
  forward.  (* p = sm->u.coo *)
  all: try solve [entailer!; apply isptr_is_pointer_or_null; auto].
  forward_call (Ews, coo, q, maxn, rp, cp, vp, gv).  (* t'1 = coo_to_csr_matrix(p) *)
  Intros vret. destruct vret as [[[[[[coo' csr] m] q'] v] ci] rp']. simpl fst in *; simpl snd in *.
  forward.  (* sm->u.csr = t'1 *)
  forward.  (* sm->graph_fixed = 1 *)
  unfold coo_rep', coo_tokens. Intros.
  to_cs.
  forward.  (* t'4 = p->row_ind *)
  free_it (tarray tuint maxn) rp gv.
  forward.  (* t'3 = p->col_ind *)
  free_it (tarray tuint maxn) cp gv.
  forward.  (* t'2 = p->val *)
  free_it (tarray tdouble maxn) vp gv.
  free_it t_coo q gv.
  assert (Hrows: coo_rows coo = csr_rows csr). {
    rewrite (csr_to_matrix_rows _ _ H2). destruct H1 as [? _]. auto. }
  Exists csr.
  entailer!.
  { simpl. split3; auto. split; auto. exists m; auto. }
  unfold sparsemat_csr. Exists q' v ci rp'.
  entailer!.
- unfold sparsemat_csr. Intros q v ci rp.
  forward.  (* t'5 = sm->graph_fixed *)
  forward_if.
  + forward.  (* return *)
    Exists csr. entailer!.
    unfold sparsemat_csr. Exists q v ci rp.
    entailer!.
  + if_contra.
Qed.

(** * [sparsemat_clear] *)

Lemma body_sparsemat_clear: semax_body Vprog Gprog f_sparsemat_clear sparsemat_clear_spec.
Proof.
start_function.
destruct s as [coo | csr]; simpl sparsemat_rep.
- unfold sparsemat_coo. Intros q maxn rp cp vp.
  unfold coo_rep', coo_tokens. Intros.
  to_cs.
  assert_PROP (isptr q) as Hq by (entailer!; isptr_fc).
  forward.  (* t'1 = sm->graph_fixed *)
  forward_if.
  all: try if_contra.
  forward.  (* p = sm->u.coo *)
  all: try solve [entailer!; apply isptr_is_pointer_or_null; auto].
  forward.  (* t'2 = p->val *)
  forward.  (* t'3 = p->n *)
  set (n := Zlength (coo_entries coo)) in *.
  rewrite (split2_data_at_Tarray_app n maxn sh tdouble) by (subst n; list_solve).
  forward_call (vp, n, sh).  (* double_clear(p->val, p->n) *)
  { entailer!. }
  cbn [sparsemat_zero sparsemat_rep]. unfold sparsemat_coo.
  entailer!.
  Exists q maxn rp cp vp.
  unfold coo_rep', coo_tokens, coo_zero. simpl coo_entries; simpl coo_rows; simpl coo_cols.
  rewrite !map_map, !Zlength_map. simpl.
  to_cs.
  rewrite (split2_data_at_Tarray_app (Zlength (coo_entries coo)) maxn sh tdouble) by list_solve.
  rewrite map_const_Zrepeat. change (Zconst Tdouble 0) with Float.zero.
  entailer!.
  apply (coo_zero_wf coo); auto.
- unfold sparsemat_csr. Intros q v ci rp.
  unfold csr_rep', csr_tokens. Intros.
  to_cs.
  assert_PROP (isptr q) as Hq by (entailer!; isptr_fc).
  assert (WF := H). destruct H.
  assert (HR := csr_rows_eq csr).
  forward.  (* t'1 = sm->graph_fixed *)
  forward_if.
  all: try if_contra.
  forward.  (* q = sm->u.csr *)
  all: try solve [entailer!; apply isptr_is_pointer_or_null; auto].
  forward.  (* t'4 = q->val *)
  forward.  (* t'5 = q->row_ptr *)
  forward.  (* t'6 = q->rows *)
  forward.  (* t'7 = q->row_ptr[q->rows] *)
  rewrite <- CSR_wf_vals', CSR_wf_vals.
  forward_call (v, Zlength (csr_col_ind csr), sh).  (* double_clear *)
  change (sparsemat_rep sh (sparsemat_zero (inr csr)) p) with (sparsemat_csr sh (csr_zero csr) p).
  assert (Hzwf: csr_matrix_wellformed (csr_zero csr)) by (apply csr_zero_wf; auto).
  assert (Hzv: csr_vals (csr_zero csr) = Zrepeat Float.zero (Zlength (csr_col_ind csr))). {
    unfold csr_zero; simpl csr_vals. rewrite CSR_wf_vals. reflexivity. }
  set (z := csr_zero csr) in *.
  assert (Hzc: csr_col_ind z = csr_col_ind csr) by reflexivity.
  assert (Hzr: csr_row_ptr z = csr_row_ptr csr) by reflexivity.
  assert (Hzcols: csr_cols z = csr_cols csr) by reflexivity.
  assert (Hzrows: csr_rows z = csr_rows csr) by reflexivity.
  clearbody z.
  unfold sparsemat_csr.
  entailer!.
  Exists q v ci rp.
  unfold csr_rep', csr_tokens.
  rewrite Hzc, Hzr, Hzcols, Hzrows, Hzv.
  to_cs.
  assert (Hm: map Vfloat (Zrepeat Float.zero (Zlength (csr_col_ind csr)))
              = Zrepeat (Vfloat Float.zero) (Zlength (csr_col_ind csr)))
    by (unfold Zrepeat; apply map_repeat).
  rewrite Hm.
  entailer!.
  rewrite Zlength_Zrepeat by list_solve. lia.
Qed.

(** * [sparsemat_get] *)

Lemma body_sparsemat_get: semax_body Vprog Gprog f_sparsemat_get sparsemat_get_spec.
Proof.
start_function.
forward_call (s, p, gv).  (* sparsemat_fix_graph(sm) *)
Intros csr.
match goal with H: sparsemat_fixed s csr |- _ => rename H into FIX end.
unfold sparsemat_csr. Intros q v ci rp.
match goal with H: csr_matrix_wellformed csr |- _ => rename H into WF end.
destruct (sparsemat_fixed_shape s csr FIX) as [Hrows Hcols].
destruct (sparsemat_fixed_matrix s csr FIX WF) as [m [Hm Hsm]].
assert_PROP (isptr q) as Hq
  by (unfold csr_rep', csr_tokens; Intros; to_cs; entailer!; isptr_fc).
assert (Hb: Zlength (csr_vals csr) <= Int.max_signed /\
            csr_rows csr < Int.max_signed /\ csr_cols csr < Int.max_signed) by
  (repeat match goal with H: _ /\ _ |- _ => destruct H end; auto).
destruct Hb as [Hb [Hr Hc]].
forward.  (* q = sm->u.csr *)
all: try solve [entailer!; apply isptr_is_pointer_or_null; auto].
forward_call (Ews, csr, q, v, ci, rp, i, j).  (* k = csr_find(q, i, j) *)
all: try solve [repeat split; auto; rep_lia].
Intros k.
destruct (csr_row_facts csr i WF ltac:(lia)) as [Hlo [Hhi _]].
assert (Hk: Znth i (csr_row_ptr csr) <= k <= Znth (i+1) (csr_row_ptr csr))
  by (destruct H1 as [[? ?] | [? ?]]; lia).
assert (Hv: Zlength (csr_vals csr) = Zlength (csr_col_ind csr)) by (destruct WF; auto).
assert (Hval := csr_lookup csr m i j k WF Hm ltac:(lia) ltac:(lia) H1).
unfold csr_rep'. Intros. to_cs.
forward.  (* t'4 = q->row_ptr *)
assert (0 <= i + 1 < Zlength (map Int.repr (csr_row_ptr csr)))
  by (rewrite Zlength_map; rewrite csr_rows_eq in *; lia).
assert (0 <= i + 1 < Zlength (csr_row_ptr csr)) by (rewrite csr_rows_eq in *; lia).
forward.  (* t'5 = row_ptr[i+1] *)
forward_if.
- (* not found *)
  rewrite if_false in Hval by lia.
  forward.  (* return 0.0 *)
  Exists csr m.
  entailer!.
  { rewrite Hval. reflexivity. }
  unfold sparsemat_csr. Exists q v ci rp.
  unfold csr_rep', csr_tokens. to_cs. entailer!.
- (* found *)
  assert (Hk': k < Znth (i+1) (csr_row_ptr csr))
    by lia.
  rewrite if_true in Hval by lia.
  forward.  (* t'2 = q->val *)
  assert (0 <= k < Zlength (map Vfloat (csr_vals csr))) by list_solve.
  assert (0 <= k < Zlength (csr_vals csr)) by lia.
  forward.  (* t'3 = val[k] *)
  forward.  (* return t'3 *)
  Exists csr m.
  entailer!.
  { rewrite Hval. reflexivity. }
  unfold sparsemat_csr. Exists q v ci rp.
  unfold csr_rep', csr_tokens. to_cs. entailer!.
Qed.

(** * [sparsemat_mvmult] *)

Lemma body_sparsemat_mvmult: semax_body Vprog Gprog f_sparsemat_mvmult sparsemat_mvmult_spec.
Proof.
start_function.
match goal with H: Zlength xv = sparsemat_cols s |- _ => rename H into Hxlen end.
match goal with H: Forall finite xv |- _ => rename H into Hxfin end.
match goal with H: forall m, sparsemat_to_matrix s m -> _ |- _ => rename H into Hmfin end.
forward_call (s, p, gv).  (* sparsemat_fix_graph(sm) *)
Intros csr.
match goal with H: sparsemat_fixed s csr |- _ => rename H into FIX end.
unfold sparsemat_csr. Intros q v ci rp.
match goal with H: csr_matrix_wellformed csr |- _ => rename H into WF end.
destruct (sparsemat_fixed_shape s csr FIX) as [Hrows Hcols].
destruct (sparsemat_fixed_matrix s csr FIX WF) as [m [Hm Hsm]].
assert_PROP (isptr q) as Hq
  by (unfold csr_rep', csr_tokens; Intros; to_cs; entailer!; isptr_fc).
assert (Hb: Zlength (csr_vals csr) <= Int.max_signed /\
            csr_rows csr < Int.max_signed /\ csr_cols csr < Int.max_signed) by
  (repeat match goal with H: _ /\ _ |- _ => destruct H end; auto).
destruct Hb as [Hb [Hr Hc]].
assert (Hmr := csr_to_matrix_rows _ _ Hm).
assert (Hmc := csr_to_matrix_cols _ _ Hm).
assert (Hfin := Hmfin m Hsm).
rewrite <- Hcols in Hmc. rewrite <- Hxlen in Hmc.
forward.  (* t'1 = sm->u.csr *)
all: try solve [entailer!; apply isptr_is_pointer_or_null; auto].
replace (sparsemat_rows s) with (matrix_rows m) by lia.
forward_call (Ews, shx, shy, q, m, csr, v, ci, rp, x, xv, y).  (* csr_matrix_vector_multiply *)
all: try solve [repeat split; auto; rep_lia].
Intros yv.
to_cs.
Exists csr m yv.
entailer!.
unfold sparsemat_csr. Exists q v ci rp.
entailer!.
replace (sparsemat_rows s) with (matrix_rows m) by lia.
cancel.
Qed.

(** ** [sparsemat_norm2] *)

Lemma body_sparsemat_norm2: semax_body Vprog Gprog f_sparsemat_norm2 sparsemat_norm2_spec.
Proof.
start_function.
forward_call (s, p, gv).  (* sparsemat_fix_graph(sm) *)
Intros csr.
match goal with H: sparsemat_fixed s csr |- _ => rename H into FIX end.
unfold sparsemat_csr. Intros q v ci rp.
match goal with H: csr_matrix_wellformed csr |- _ => rename H into WF end.
assert_PROP (isptr q) as Hq
  by (unfold csr_rep', csr_tokens; Intros; to_cs; entailer!; isptr_fc).
assert (Hb: Zlength (csr_vals csr) <= Int.max_signed /\
            csr_rows csr < Int.max_signed /\ csr_cols csr < Int.max_signed) by
  (repeat match goal with H: _ /\ _ |- _ => destruct H end; auto).
destruct Hb as [Hb [Hr Hc]].
forward.  (* t'2 = sm->u.csr *)
all: try solve [entailer!; apply isptr_is_pointer_or_null; auto].
forward_call (Ews, csr, q, v, ci, rp).  (* csr_matrix_norm2 *)
all: try solve [repeat split; auto; rep_lia].
Intros r.
to_cs.
forward.  (* return t'1 *)
Exists csr r.
entailer!.
unfold sparsemat_csr. Exists q v ci rp.
entailer!.
Qed.
