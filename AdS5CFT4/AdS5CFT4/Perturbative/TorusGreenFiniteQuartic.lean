import AdS5CFT4.Perturbative.TorusGreenTwoEdge
import AdS5CFT4.Perturbative.TorusQuartetReindex
/-! Actual finite Fourier polynomial fourth moment via the square
measured in the previously constructed L² torus. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Torus
open Complex Real MeasureTheory Filter Finset
open scoped ENNReal InnerProductSpace
open TorusQuartic

theorem wave_add(k l:Labels)(p:ℝ×ℝ):
    wave (k+l) p=wave k p*wave l p:=by
  unfold wave
  simp only [mode_formula,←Complex.exp_add,Pi.add_apply,Int.cast_add]
  congr 1
  ring

def waveAt(p:ℝ≥0∞)(k:Labels):Lp ℂ p cell:=(wave_memLp k p).toLp (wave k)

def partialAt(p:ℝ≥0∞)(a:Labels→ℝ)(s:Finset Labels):Lp ℂ p cell:=
  ∑ k∈s,(a k:ℂ) • waveAt p k

theorem partialAt_ae(p:ℝ≥0∞)(a:Labels→ℝ)(s:Finset Labels):
    (partialAt p a s : ℝ×ℝ→ℂ)=ᵐ[cell] fun x=>∑ k∈s,(a k:ℂ)*wave k x:=by
  unfold partialAt
  have H:∀ᵐ x ∂cell,∀ k∈s,((a k:ℂ) • waveAt p k) x=(a k:ℂ)*wave k x:=by
    rw [eventually_all_finset]
    intro k hk
    filter_upwards [Lp.coeFn_smul (a k:ℂ) (waveAt p k),
      MemLp.coeFn_toLp (wave_memLp k p)] with x hs hw
    change ((a k:ℂ) • waveAt p k) x=(a k:ℂ)*waveAt p k x at hs
    change waveAt p k x=wave k x at hw
    rw [hs,hw]
  filter_upwards [Lp.coeFn_fun_finsetSum s (fun k=>(a k:ℂ) • waveAt p k),H] with x h hx
  exact h.trans (sum_congr rfl hx)

def squaredPartial(a:Labels→ℝ)(s:Finset Labels):Lp ℂ 2 cell:=
  ∑ k∈s.product s,((a k.1*a k.2:ℝ):ℂ) • waveLp (k.1+k.2)

theorem squaredPartial_ae(a:Labels→ℝ)(s:Finset Labels):
    (squaredPartial a s : ℝ×ℝ→ℂ)=ᵐ[cell] fun x=>(partialAt 4 a s x)^2:=by
  unfold squaredPartial
  have H:(fun x=>(∑ k∈s.product s,((a k.1*a k.2:ℝ):ℂ) • waveLp (k.1+k.2)) x)
      =ᵐ[cell] fun x=>∑ k∈s.product s,((a k.1*a k.2:ℝ):ℂ)*wave (k.1+k.2) x:=by
    have A:∀ᵐ x ∂cell,∀ k∈s.product s,
        (((a k.1*a k.2:ℝ):ℂ) • waveLp (k.1+k.2)) x=
          ((a k.1*a k.2:ℝ):ℂ)*wave (k.1+k.2) x:=by
      rw [eventually_all_finset]
      intro k hk
      filter_upwards [Lp.coeFn_smul ((a k.1*a k.2:ℝ):ℂ) (waveLp (k.1+k.2)),
        MemLp.coeFn_toLp (wave_memLp (k.1+k.2) 2)] with x hs hw
      change _=((a k.1*a k.2:ℝ):ℂ)*waveLp (k.1+k.2) x at hs
      change waveLp (k.1+k.2) x=wave (k.1+k.2) x at hw
      rw [hs,hw]
    filter_upwards [Lp.coeFn_fun_finsetSum (s.product s)
      (fun k=>((a k.1*a k.2:ℝ):ℂ) • waveLp (k.1+k.2)),A] with x h hx
    exact h.trans (sum_congr rfl hx)
  filter_upwards [H,partialAt_ae 4 a s] with x hx hp
  rw [hx,hp,pow_two]
  calc
    _=(∑ k∈s,∑ l∈s,((a k*a l:ℝ):ℂ)*wave (k+l) x):=Finset.sum_product s s _
    _=_:=by
      simp only [wave_add,Complex.ofReal_mul]
      simp_rw [Finset.sum_mul,Finset.mul_sum]
      apply sum_congr rfl
      intro k hk
      apply sum_congr rfl
      intro l hl
      ring

theorem cellL2_norm_integral(f:Lp ℂ 2 cell):(∫ x,‖f x‖^2 ∂cell)=‖f‖^2:=by
  have H:=inner_self_eq_norm_sq_to_K (𝕜:=ℂ) f
  rw [MeasureTheory.L2.inner_def] at H
  simp only [inner_self_eq_norm_sq_to_K] at H
  apply Complex.ofReal_injective
  calc (((∫x,‖f x‖^2 ∂cell):ℝ):ℂ)=(∫x,((‖f x‖^2:ℝ):ℂ) ∂cell):=integral_complex_ofReal.symm
       _=(∫x,(‖f x‖:ℂ)^2 ∂cell):=by simp only [Complex.ofReal_pow]
       _=(‖f‖:ℂ)^2:=H
       _=((‖f‖^2:ℝ):ℂ):=(Complex.ofReal_pow _ _).symm

theorem actual_fourth_integral(a:Labels→ℝ)(s:Finset Labels):
    (∫ x,‖partialAt 4 a s x‖^4 ∂cell)=‖squaredPartial a s‖^2:=by
  rw [←cellL2_norm_integral]
  apply integral_congr_ae
  filter_upwards [squaredPartial_ae a s] with x hx
  rw [hx,norm_pow]
  ring

theorem actual_square_inner(a:Labels→ℝ)(s:Finset Labels):
    (‖squaredPartial a s‖^2:ℂ)=
      ∑ p∈s.product s,∑ q∈s.product s,
        if p.1+p.2=q.1+q.2 then
          ((a p.1*a p.2*a q.1*a q.2:ℝ):ℂ) else 0:=by
  calc
    _=inner ℂ (squaredPartial a s) (squaredPartial a s):=(inner_self_eq_norm_sq_to_K (𝕜:=ℂ) _).symm
    _=_:=by
      unfold squaredPartial
      simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,wave_inner,
        Complex.conj_ofReal]
      apply sum_congr rfl
      intro p hp
      rw [mul_sum]
      apply sum_congr rfl
      intro q hq
      by_cases H:p.1+p.2=q.1+q.2
      · rw [if_pos H.symm,if_pos H,mul_one]
        push_cast
        ring
      · rw [if_neg (Ne.symm H),if_neg H,mul_zero,mul_zero]

theorem actual_fourth_bound(a:Labels→ℝ)(s:Finset Labels)(ha:∀k,0≤a k):
    (∫ x,‖partialAt 4 a s x‖^4 ∂cell)≤(∑ k∈s,(a k)^(4/3:ℝ))^3:=by
  rw [actual_fourth_integral]
  have E:‖squaredPartial a s‖^2=∑ z∈quartet s,quadProduct a z:=by
    apply Complex.ofReal_injective
    have H:=actual_square_inner a s
    rw [Complex.ofReal_pow,H]
    rw [←quartet_reindex]
    push_cast
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro q hq
    split_ifs <;> simp
  rw [E]
  exact actual_quartet_bound s a ha

#print axioms actual_fourth_bound
end AdS5CFT4.Perturbative.Torus
