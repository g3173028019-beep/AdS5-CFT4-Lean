import AdS5CFT4.Gauge.MagneticLandauRows

/-! # Complete lowest-Landau degeneracy, not a label count
Square-normalizable Dirac rows with magnetic translations are exactly
free coefficients on Z/M for one chirality, and zero for the other.
Gaussian summability is uniform enough to reconstruct Fourier slices;
arbitrary higher Landau levels are not counted here. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticLandau
open Complex Real Filter Set
open scoped Topology BigOperators
def wave (d:Box) (c:ZMod (M d)→ℂ) (k:ℤ) (x:ℝ):=c (k:ZMod (M d))*(gauss d 1 k x:ℂ)
theorem gauss_summable (d:Box) {s:ℝ} (ps:0<s) (x:ℝ):Summable (fun k:ℤ=>gauss d s k x):=by
  let T:=s*d.B*(step d)^2/(2*Real.pi)
  let S:=|s*d.B*x*step d|/(2*Real.pi)
  have t0:0<T:=by unfold T;have q:=step_pos d;have q':=d.b_pos;positivity
  have b:=summable_pow_mul_jacobiTheta₂_term_bound S t0 0
  simp only [pow_zero,Int.cast_one,one_mul] at b
  apply Summable.of_nonneg_of_le (fun k=>(Real.exp_pos _).le) _ b
  intro k;apply Real.exp_le_exp.mpr
  have a:s*d.B*x*step d*(k:ℝ)≤ abs (s*d.B*x*step d) * abs (k:ℝ):=by rw [←abs_mul];exact le_abs_self _
  have xn:0≤s*d.B*x^2:=mul_nonneg (mul_nonneg ps.le d.b_pos.le) (sq_nonneg _)
  have ee : -Real.pi*(T*(k:ℝ)^2-2*S*(|k|:ℤ)) =
      -s*d.B*(step d)^2/2*(k:ℝ)^2 + abs (s*d.B*x*step d) * abs (k:ℝ) := by
    unfold T S;push_cast;field_simp [Real.pi_ne_zero];ring
  rw [ee];unfold center;nlinarith
theorem wave_sum (d:Box) (c:ZMod (M d)→ℂ) (x:ℝ):
    Summable (fun k:ℤ=>‖wave d c k x‖) ∧ Summable (fun k:ℤ=>‖wave d c k x‖^2):=by
  let C:=∑i:ZMod (M d),‖c i‖
  have b (k:ℤ):‖c (k:ZMod (M d))‖≤C:=Finset.single_le_sum (fun i _=>norm_nonneg (c i)) (Finset.mem_univ _)
  have n (k:ℤ):‖wave d c k x‖=‖c k‖*gauss d 1 k x:=by
    simp only [wave,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0<gauss d 1 k x from Real.exp_pos _)]
  have h (k:ℤ):gauss d 1 k x≤1:=by apply Real.exp_le_one_iff.mpr;have q:=d.b_pos; nlinarith [mul_nonneg q.le (sq_nonneg (x-center d k))]
  have z:=gauss_summable d (by norm_num:0<(1:ℝ)) x
  have x1:Summable (fun k:ℤ=>‖wave d c k x‖):=by
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ (z.mul_left C)
    intro k;rw [n];exact mul_le_mul_of_nonneg_right (b k) (Real.exp_pos _).le
  refine ⟨x1,Summable.of_nonneg_of_le (fun k=>sq_nonneg _) (fun k=>?_) (x1.mul_left C)⟩
  rw [pow_two];apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [n];exact (mul_le_of_le_one_right (norm_nonneg _) (h k)).trans (b k)
theorem wave_solves (d:Box) (c:ZMod (M d)→ℂ):solves d 1 (wave d c) ∧ glued d (wave d c) ∧ normal (wave d c):=by
  refine ⟨?_,?_,(wave_sum d c 0).2⟩
  · intro k x;apply ((gauss_jet d 1 k x).ofReal_comp.const_mul (c k)).congr_deriv;unfold wave;push_cast;ring
  · intro k x;unfold wave;rw [gshift];simp
theorem complete (d:Box) (F:Row):
    solves d 1 F ∧ glued d F ∧ normal F ↔ ∃! c:ZMod (M d)→ℂ,F=wave d c:=by
  constructor
  · rintro ⟨e,g,_⟩
    let c:ZMod (M d)→ℂ:=fun i=>amp d F (i.val:ℤ)
    have v:F=wave d c:=by funext k x;rw [classify_row d 1 F e];unfold wave c;rw [periodic_repr d _ (amp_period d F g)]
    refine ⟨c,v,?_⟩
    intro c' e;funext i
    have a:=congrFun (congrFun e (i.val:ℤ)) (center d (i.val:ℤ))
    change c' i=F (i.val:ℤ) (center d (i.val:ℤ));rw [a];simp [wave,gcenter,ZMod.natCast_zmod_val]
  · rintro ⟨c,h,_⟩;rw [h];exact wave_solves d c

theorem opposite_empty (d:Box) {F:Row} (e:solves d (-1) F) (g:glued d F) (h:normal F):
    F=0:=by
  have zero (k:ℤ):amp d F k=0:=by
    by_contra n
    let j:=fun m:ℕ=>k+(m:ℤ)*(M d:ℤ)
    have inj:Function.Injective j:=by
      intro x y q;change k+(x:ℤ)*(M d:ℤ)=k+(y:ℤ)*(M d:ℤ) at q
      exact_mod_cast mul_right_cancel₀ (show (M d:ℤ)≠0 by exact_mod_cast NeZero.ne (M d)) (add_left_cancel q)
    have z:=(h.comp_injective inj).tendsto_atTop_zero
    have base:0<‖amp d F k‖^2:=sq_pos_of_pos (norm_pos_iff.mpr n)
    have lower (m:ℕ):‖amp d F k‖^2≤‖F (j m) 0‖^2:=by
      rw [classify_row d (-1) F e,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0<gauss d (-1) (j m) 0 from Real.exp_pos _)]
      have a:amp d F (j m)=amp d F k:=(amp_period d F g).int_mul (m:ℤ) k
      rw [a];apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      apply le_mul_of_one_le_right (norm_nonneg _)
      apply Real.one_le_exp_iff.mpr;have b:=d.b_pos; nlinarith [mul_nonneg b.le (sq_nonneg (0-center d (j m)))]
    exact not_lt_of_ge (le_of_tendsto_of_tendsto' (tendsto_const_nhds (x:=‖amp d F k‖^2)) z lower) base
  funext k x;rw [classify_row d (-1) F e,zero,zero_mul];rfl
#print axioms complete
#print axioms opposite_empty
end AdS5CFT4.Gauge.MagneticLandau
