import AdS5CFT4.Moduli.D3PartialNear

/-! Uniform all-angular-degree crossover estimate. The exact
ℓ-dependent kernel is derived in the prior leaf; only its universal
bound enters below. Small frequency is not assumed pointwise uniform
at the inversion radius: the integrated warp perturbation is O(a). -/
noncomputable section
set_option maxHeartbeats 500000
namespace AdS5CFT4.Moduli.Absorb.Partial
open Complex Real Set MeasureTheory Filter
open scoped Topology

theorem potential_bound {a t:ℝ}(ap:0<a)(ht:a≤t):
    0≤potential a t ∧ potential a t≤2:=by
  have tp:=ap.trans_le ht
  have L:a^4≤t^4:=by gcongr
  unfold potential
  exact ⟨by positivity,by linarith [(div_le_one (pow_pos tp 4)).mpr L]⟩

def stateSize {ℓ:ℕ}{a:ℝ}(D:FullPair ℓ a):ℝ:=2*‖D.g 1‖+‖D.v 1‖/2
def stateShift {ℓ:ℕ}{a:ℝ}(D:FullPair ℓ a)(E:FullPair ℓ 0):ℝ:=
    ‖D.g 1-E.g 1‖+‖D.v 1-E.v 1‖/4

theorem point_bound {ℓ:ℕ}{a x C:ℝ}(D:FullPair ℓ a)(ap:0<a)(ax:a≤x)(xl:x≤1)
    (Cp:0≤C)(bound:∀t∈Icc a 1,‖D.g t‖≤C):
    ‖D.g x‖≤‖D.g 1‖+‖D.v 1‖/4+C/2:=by
  have xp:=ap.trans_le ax
  have K(t:ℝ)(ht:t∈uIoc x 1):
      ‖(nearKernel ℓ x t:ℂ)*(potential a t:ℂ)*D.g t‖≤C/2:=by
    rw [uIoc_of_le xl] at ht
    have k:=nearKernel_pos (ℓ:=ℓ) xp ht.1.le
    have v:=potential_bound ap (ax.trans ht.1.le)
    have k0:nearKernel ℓ x t≤1/4:=k.2.trans (by linarith [ht.2])
    have p:=bound t ⟨ax.trans ht.1.le,ht.2⟩
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg k.1,abs_of_nonneg v.1]
    calc
      _≤(1/4:ℝ)*2*C:=mul_le_mul (mul_le_mul k0 v.2 v.1 (by norm_num)) p (norm_nonneg _) (by norm_num)
      _=_:=by ring
  have I:=intervalIntegral.norm_integral_le_of_norm_le_const K
  rw [abs_of_nonneg (sub_nonneg.mpr xl)] at I
  have J:=I.trans (mul_le_of_le_one_right (by positivity) (show 1-x≤1 by linarith))
  have k:=nearKernel_pos (ℓ:=ℓ) xp xl
  have A:‖(nearKernel ℓ x 1:ℂ)*D.v 1‖≤‖D.v 1‖/4:=by
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg k.1]
    exact (mul_le_mul_of_nonneg_right k.2 (norm_nonneg _)).trans_eq (by ring)
  rw [true_near_integral D xp xl]
  let B:=∫t in x..1,(nearKernel ℓ x t:ℂ)*(potential a t:ℂ)*D.g t
  let V:=(nearKernel ℓ x 1:ℂ)*D.v 1
  change ‖D.g 1-V-B‖≤_
  calc
    _≤‖D.g 1-V‖+‖B‖:=norm_sub_le _ _
    _≤‖D.g 1‖+‖V‖+‖B‖:=add_le_add_right (norm_sub_le _ _) _
    _≤‖D.g 1‖+‖D.v 1‖/4+C/2:=add_le_add (add_le_add_left A _) J

theorem uniform_bound {ℓ:ℕ}{a:ℝ}(D:FullPair ℓ a)(ap:0<a)(al:a≤1):
    ∀x∈Icc a 1,‖D.g x‖≤stateSize D:=by
  have C:ContinuousOn (fun x=>‖D.g x‖) (Icc a 1):=
    fun x hx=>((D.d x (ap.trans_le hx.1)).continuousAt.norm).continuousWithinAt
  obtain ⟨y,hy,p⟩:=isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr al) C
  have B:=point_bound D ap hy.1 hy.2 (norm_nonneg _) (fun t ht=>p ht)
  intro x hx
  have H:‖D.g x‖≤‖D.g y‖:=p hx
  unfold stateSize
  linarith

theorem potential_kernel_error {ℓ:ℕ}{a x t:ℝ}(ap:0<a)(ax:a≤x)(xt:x≤t):
    nearKernel ℓ x t*(a^4/t^4)≤a/4:=by
  have tp:=ap.trans_le (ax.trans xt)
  have kp:=nearKernel_pos (ℓ:=ℓ) (ap.trans_le ax) xt
  have W:a^3≤t^3:=by gcongr;exact ax.trans xt
  calc
    _≤t/4*(a^4/t^4):=mul_le_mul_of_nonneg_right kp.2 (by positivity)
    _=a/4*(a^3/t^3):=by field_simp <;>ring
    _≤a/4*1:=mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr W) (by positivity)
    _=_:=by ring

theorem nearDifference {ℓ:ℕ}{a x:ℝ}(D:FullPair ℓ a)(E:FullPair ℓ 0)(xp:0<x)(xl:x≤1):
    D.g x-E.g x=(D.g 1-E.g 1)-(nearKernel ℓ x 1:ℂ)*(D.v 1-E.v 1)-
      ∫t in x..1,((nearKernel ℓ x t:ℂ)*(potential a t:ℂ)*D.g t-
        (nearKernel ℓ x t:ℂ)*(potential 0 t:ℂ)*E.g t):=by
  have ci {b:ℝ}(F:FullPair ℓ b):IntervalIntegrable
      (fun t=>(nearKernel ℓ x t:ℂ)*(potential b t:ℂ)*F.g t) volume x 1:=by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have tp:0<t:=xp.trans_le ((uIcc_of_le xl) ▸ ht).1
    have dc:=(F.d t tp).continuousAt
    apply ContinuousAt.continuousWithinAt
    unfold nearKernel potential
    fun_prop (disch:=positivity)
  rw [intervalIntegral.integral_sub (ci D) (ci E),true_near_integral D xp xl,true_near_integral E xp xl]
  ring

theorem comparison_point {ℓ:ℕ}{a x C:ℝ}(D:FullPair ℓ a)(E:FullPair ℓ 0)(ap:0<a)
    (ax:a≤x)(xl:x≤1)(Cp:0≤C)(bound:∀t∈Icc a 1,‖D.g t-E.g t‖≤C):
    ‖D.g x-E.g x‖≤stateShift D E+C/4+a*stateSize D/4:=by
  have xp:=ap.trans_le ax
  have S0:0≤stateSize D:=by unfold stateSize;positivity
  have K(t:ℝ)(ht:t∈uIoc x 1):
      ‖(nearKernel ℓ x t:ℂ)*(potential a t:ℂ)*D.g t-
        (nearKernel ℓ x t:ℂ)*(potential 0 t:ℂ)*E.g t‖≤C/4+a*stateSize D/4:=by
    rw [uIoc_of_le xl] at ht
    have k:=nearKernel_pos (ℓ:=ℓ) xp ht.1.le
    have k0:nearKernel ℓ x t≤1/4:=k.2.trans (by linarith [ht.2])
    have p:=bound t ⟨ax.trans ht.1.le,ht.2⟩
    have b:=uniform_bound D ap (ax.trans xl) t ⟨ax.trans ht.1.le,ht.2⟩
    have E0:(nearKernel ℓ x t:ℂ)*(potential a t:ℂ)*D.g t-
        (nearKernel ℓ x t:ℂ)*(potential 0 t:ℂ)*E.g t=
        (nearKernel ℓ x t:ℂ)*(D.g t-E.g t)+((nearKernel ℓ x t*(a^4/t^4):ℝ):ℂ)*D.g t:=by
      simp [potential]
      ring
    rw [E0]
    apply (norm_add_le _ _).trans
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg k.1,
      abs_of_nonneg (show 0≤a^4/t^4 by positivity)]
    have E1:=mul_le_mul k0 p (norm_nonneg _) (by norm_num)
    have E2:=mul_le_mul (potential_kernel_error (ℓ:=ℓ) ap ax ht.1.le) b (norm_nonneg _) (by positivity)
    linarith
  have I:=intervalIntegral.norm_integral_le_of_norm_le_const K
  rw [abs_of_nonneg (sub_nonneg.mpr xl)] at I
  have I':=I.trans (mul_le_of_le_one_right (by positivity) (show 1-x≤1 by linarith))
  have k:=nearKernel_pos (ℓ:=ℓ) xp xl
  have A:‖(nearKernel ℓ x 1:ℂ)*(D.v 1-E.v 1)‖≤‖D.v 1-E.v 1‖/4:=by
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg k.1]
    exact (mul_le_mul_of_nonneg_right k.2 (norm_nonneg _)).trans_eq (by ring)
  rw [nearDifference D E xp xl]
  let B:=∫t in x..1,((nearKernel ℓ x t:ℂ)*(potential a t:ℂ)*D.g t-
        (nearKernel ℓ x t:ℂ)*(potential 0 t:ℂ)*E.g t)
  let V:=(nearKernel ℓ x 1:ℂ)*(D.v 1-E.v 1)
  let Y:=D.g 1-E.g 1
  change ‖Y-V-B‖≤_
  calc
    _≤‖Y-V‖+‖B‖:=norm_sub_le _ _
    _≤‖Y‖+‖V‖+‖B‖:=add_le_add_right (norm_sub_le _ _) _
    _≤‖Y‖+‖D.v 1-E.v 1‖/4+(C/4+a*stateSize D/4):=add_le_add (add_le_add_left A _) I'
    _=_:=by unfold stateShift Y;ring

theorem uniform_comparison {ℓ:ℕ}{a:ℝ}(D:FullPair ℓ a)(E:FullPair ℓ 0)(ap:0<a)(al:a≤1):
    ∀x∈Icc a 1,‖D.g x-E.g x‖≤2*stateShift D E+a*stateSize D:=by
  have C:ContinuousOn (fun x=>‖D.g x-E.g x‖) (Icc a 1):=fun x hx=>
    (((D.d x (ap.trans_le hx.1)).continuousAt.sub (E.d x (ap.trans_le hx.1)).continuousAt).norm).continuousWithinAt
  obtain ⟨y,hy,p⟩:=isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr al) C
  have H:=comparison_point D E ap hy.1 hy.2 (norm_nonneg _) (fun t ht=>p ht)
  have S:0≤stateShift D E:=by unfold stateShift;positivity
  have A:0≤a*stateSize D:=by unfold stateSize;positivity
  intro x hx
  have B:‖D.g x-E.g x‖≤‖D.g y-E.g y‖:=p hx
  linarith

#print axioms uniform_bound
#print axioms uniform_comparison
end AdS5CFT4.Moduli.Absorb.Partial
