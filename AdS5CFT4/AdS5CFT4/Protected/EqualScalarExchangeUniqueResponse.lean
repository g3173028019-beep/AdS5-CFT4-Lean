import AdS5CFT4.Protected.EqualScalarExchangeRegular
/-! The checked finite response is the unique solution in the
regular normalized invariant profile class. No assumption that a
distributional Green convolution belongs to that class; that is
a separate issue of the global AdS boundary problem. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MixedExchange.EqualPair
open Real Set Witten Witten.Contact Extreme

def regularField(n d:ℕ)(a b:E4)(g:ℝ→ℝ)(z:ℝ)(X:E4):ℝ:=
 (dist a b^2)⁻¹^(n+d+2)*factored n g (vPair a b z X)

lemma profile_all_points{s:ℕ}(hs:0<s)(d:ℕ){a b:E4}(hab:a≠b)(X:E4)(z:ℝ):
 response s a b d z X=
 (uPair a b z X)^s/(dist a b^2)^(d+1)*profile s d (dist a b^2*uPair a b z X):=by
 have Q:dist a b^2≠0:=pow_ne_zero _ (dist_pos.mpr hab).ne'
 induction d with
 | zero=>
   unfold response profile denominator
   rw [pair_shape_all]
   simp only [zero_add,pow_one]
   have S:(s:ℝ)≠0:=by exact_mod_cast hs.ne'
   field_simp [Q,S] <;>ring
 | succ d ih=>
   simp only [response,profile]
   rw [ih,pair_shape_all]
   unfold denominator
   have J:((s+d+1:ℕ):ℝ)≠0:=by positivity
   rw [show s+d+1=s+(d+1) by omega,pow_add,mul_pow,pow_succ (dist a b^2) (d+1)]
   field_simp [Q,J,pow_ne_zero _ Q] <;>ring

theorem original_regular_field(n d:ℕ){a b:E4}(hab:a≠b):
 response (n+1) a b d=regularField n d a b (profile (n+1) d):=by
 funext z X
 rw [profile_all_points (by omega) d hab X z]
 unfold regularField factored vPair
 rw [inv_pow,mul_pow,show n+d+2=n+1+(d+1) by omega,pow_add]
 have Q:dist a b^2≠0:=pow_ne_zero _ (dist_pos.mpr hab).ne'
 field_simp [Q,pow_ne_zero _ Q] <;>ring

lemma smooth_factored_vert(n:ℕ)(g:ℝ→ℝ)(a b X:E4){z:ℝ}(hz:0<z)(hg:ContDiff ℝ 2 g):
 ContDiffAt ℝ 2 (fun w=>factored n g (vPair a b w X)) z:=by
 have G:ContDiff ℝ 2 (factored n g):=(contDiff_id.pow _).mul hg
 exact G.contDiffAt.comp z (v_vert a b X hz)
lemma smooth_factored_horiz(n:ℕ)(g:ℝ→ℝ)(a b X:E4){z:ℝ}(hz:0<z)(hg:ContDiff ℝ 2 g)(i:Fin 4):
 ContDiffAt ℝ 2 (onLine (fun w y=>factored n g (vPair a b w y)) z X i) 0:=by
 have G:ContDiff ℝ 2 (factored n g):=(contDiff_id.pow _).mul hg
 exact G.contDiffAt.comp 0 (v_horiz a b X hz i)

theorem regular_response_unique(n d:ℕ){a b:E4}(hab:a≠b)(g:ℝ→ℝ)(hg:ContDiff ℝ 2 g)
 (eq:∀z:ℝ,0<z→∀X:E4,op (n+1) (regularField n d a b g) z X=tracePair (n+1+d+1) a b z X):
 Set.EqOn g (profile (n+1) d) (Icc 0 1):=by
 let P:=profile (n+1) d
 have hp:ContDiff ℝ 2 P:=profile_smooth _ _
 let H:=fun v=>g v-P v
 have HH:ContDiff ℝ 2 H:=hg.sub hp
 let q:ℝ:=(dist a b^2)⁻¹^(n+d+2)
 have qne:q≠0:=pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ (dist_pos.mpr hab).ne'))
 have E:∀z:ℝ,0<z→∀X:E4,op (n+1) (fun w y=>factored n H (vPair a b w y)) z X=0:=by
   intro z hz X
   have L:=eq z hz X
   have R:=true_KG (show 0<n+1 by omega) d hab X hz
   rw [original_regular_field n d hab] at R
   unfold regularField at L R
   rw [op_scale] at L R
   have F:(fun w y=>factored n H (vPair a b w y))=
      fun w y=>factored n g (vPair a b w y)+(-1:ℝ)*factored n P (vPair a b w y):=by
     funext w y
     unfold factored H;ring
   rw [F,op_add _ _ _ _ _
      (smooth_factored_vert n g a b X hz hg) (contDiffAt_const.mul (smooth_factored_vert n P a b X hz hp))
      (smooth_factored_horiz n g a b X hz hg)
      (fun i=>contDiffAt_const.mul (smooth_factored_horiz n P a b X hz hp i)),op_scale]
   have K:q*op (n+1) (fun w y=>factored n g (vPair a b w y)) z X=q*op (n+1) (fun w y=>factored n P (vPair a b w y)) z X:=L.trans R.symm
   rw [mul_left_cancel₀ qne K]
   ring
 have U:=physical_homogeneous_unique n hab H HH E
 intro v hv
 exact sub_eq_zero.mp (U hv)

#print axioms original_regular_field
#print axioms regular_response_unique
end AdS5CFT4.Protected.Witten.MixedExchange.EqualPair
