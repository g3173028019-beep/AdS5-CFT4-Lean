import AdS5CFT4.Moduli.D3PartialWave

/-! Exact higher angular momentum raising of original weighted free
radial solutions. Endpoints are proved from independent base
normalization, not by assuming Bessel asymptotics at each higher level. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Partial
open Complex Real Filter Set
open scoped Topology

structure FreePair(ℓ:ℕ) where
  g:ℝ→ℂ
  v:ℝ→ℂ
  d:∀x:ℝ,0<x→HasDerivAt g (v x) x
  dd:∀x:ℝ,0<x→HasDerivAt v (((2*(ℓ:ℂ)+3)/(x:ℂ))*v x-g x) x

def raisePair {ℓ:ℕ}(D:FreePair ℓ):FreePair (ℓ+1) where
  g:=fun x=>I*((2*(ℓ:ℂ)+4)*D.g x-(x:ℂ)*D.v x)
  v:=fun x=>I*(x:ℂ)*D.g x
  d:=by
    intro x xp
    have c:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 x:=by simpa using (hasDerivAt_id x).ofReal_comp
    have M:=(((D.d x xp).const_mul (2*(ℓ:ℂ)+4)).fun_sub (c.fun_mul (D.dd x xp))).const_mul I
    apply M.congr_deriv
    have nx:(x:ℂ)≠0:=by exact_mod_cast xp.ne'
    field_simp [nx] <;>ring
  dd:=by
    intro x xp
    have c:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 x:=by simpa using (hasDerivAt_id x).ofReal_comp
    have M:=(c.fun_mul (D.d x xp)).const_mul I
    have M':HasDerivAt (fun t:ℝ=>I*(t:ℂ)*D.g t) (I*(D.g x+(x:ℂ)*D.v x)) x:=by
      convert M using 1 <;> first | rfl | (funext t;ring) | ring
    apply M'.congr_deriv
    have nx:(x:ℂ)≠0:=by exact_mod_cast xp.ne'
    push_cast
    field_simp [nx] <;>ring


def ladder(base:FreePair 0):(ℓ:ℕ)→FreePair ℓ
  | 0 =>base
  | ℓ+1 =>raisePair (ladder base ℓ)
def ladderDatum(C:ℂ):ℕ→ℂ
  | 0 =>C
  | ℓ+1 =>I*(2*(ℓ:ℂ)+4)*ladderDatum C ℓ

theorem ladderDatum_norm(C:ℂ)(ℓ:ℕ):
    ‖ladderDatum C ℓ‖^2=(2:ℝ)^(2*ℓ)*((ℓ+1).factorial:ℝ)^2*‖C‖^2:=by
  induction ℓ with
  |zero=>simp [ladderDatum]
  |succ ℓ ih=>
    have E:((2:ℂ)*(ℓ:ℂ)+4)=((2*(ℓ:ℝ)+4:ℝ):ℂ):=by push_cast;rfl
    simp only [ladderDatum,norm_mul,norm_I,one_mul,mul_pow,E,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (show 0<2*(ℓ:ℝ)+4 by positivity),ih]
    rw [show 2*(ℓ+1)=2*ℓ+2 by omega,pow_add,Nat.factorial_succ (ℓ+1)]
    push_cast
    ring

private theorem real_zero_cast:
    Tendsto (fun x:ℝ=>(x:ℂ)) (𝓝[>]0) (𝓝 0):=by
  have L:Tendsto (fun x:ℝ=>x) (𝓝[>]0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  simpa [Function.comp_def,Complex.ofReal_inv] using (Complex.continuous_ofReal.tendsto 0).comp L

theorem ladder_origin(base:FreePair 0)(C:ℂ)(ℓ:ℕ)
    (G0:Tendsto base.g (𝓝[>]0) (𝓝 C))
    (V0:Tendsto (fun x:ℝ=>(x:ℂ)*base.v x) (𝓝[>]0) (𝓝 0)):
    Tendsto (ladder base ℓ).g (𝓝[>]0) (𝓝 (ladderDatum C ℓ)) ∧
      Tendsto (fun x:ℝ=>(x:ℂ)*(ladder base ℓ).v x) (𝓝[>]0) (𝓝 0):=by
  induction ℓ with
  |zero=>exact ⟨G0,V0⟩
  |succ ℓ ih=>
    obtain ⟨g,v⟩:=ih
    constructor
    · have M:=((g.const_mul (2*(ℓ:ℂ)+4)).sub v).const_mul I
      simp only [sub_zero] at M
      have E:I*((2*(ℓ:ℂ)+4)*ladderDatum C ℓ)=ladderDatum C (ℓ+1):=by rw [ladderDatum];ring
      rw [E] at M
      apply M.congr
      intro x
      simp [ladder,raisePair,ladderDatum] <;>ring
    · have M:=((real_zero_cast.pow 2).mul g).const_mul I
      simp only [zero_pow (by decide:2≠0),zero_mul,mul_zero] at M
      apply M.congr
      intro x
      simp [ladder,raisePair] <;>ring


def ladderScale(s:ℝ→ℂ)(ℓ:ℕ)(x:ℝ):ℂ:=s x*(x:ℂ)^ℓ
theorem ladderScale_ne(s:ℝ→ℂ)(ℓ:ℕ){x:ℝ}(xp:0<x)(h:s x≠0):ladderScale s ℓ x≠0:=by
  have nx:(x:ℂ)≠0:=by exact_mod_cast xp.ne'
  exact mul_ne_zero h (pow_ne_zero _ nx)
theorem ladderScale_succ(s:ℝ→ℂ)(ℓ:ℕ)(x:ℝ):ladderScale s (ℓ+1) x=ladderScale s ℓ x*(x:ℂ):=by
  unfold ladderScale
  rw [pow_succ]
  ring

private theorem inverse_cast_top:
    Tendsto (fun x:ℝ=>(x:ℂ)⁻¹) atTop (𝓝 0):=by
  have L:Tendsto (fun x:ℝ=>x⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  simpa [Function.comp_def,Complex.ofReal_inv] using (Complex.continuous_ofReal.tendsto 0).comp L

theorem ladder_outgoing(base:FreePair 0)(s:ℝ→ℂ)(ℓ:ℕ)
    (sn:∀x:ℝ,0<x→s x≠0)
    (G0:Tendsto (fun x:ℝ=>base.g x/s x) atTop (𝓝 1))
    (V0:Tendsto (fun x:ℝ=>base.v x/s x) atTop (𝓝 I)):
    Tendsto (fun x:ℝ=>(ladder base ℓ).g x/ladderScale s ℓ x) atTop (𝓝 1) ∧
      Tendsto (fun x:ℝ=>(ladder base ℓ).v x/ladderScale s ℓ x) atTop (𝓝 I):=by
  induction ℓ with
  |zero=>simpa [ladder,ladderScale] using And.intro G0 V0
  |succ ℓ ih=>
    obtain ⟨g,v⟩:=ih
    constructor
    · have M:=((((inverse_cast_top.const_mul (2*(ℓ:ℂ)+4)).mul g).sub v).const_mul I)
      have E:I*((2*(ℓ:ℂ)+4)*0*1-I)=1:=by simp [mul_neg,←pow_two,Complex.I_sq]
      rw [E] at M
      apply M.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with x xp
      have nx:(x:ℂ)≠0:=by exact_mod_cast xp.ne'
      rw [ladder,raisePair,ladderScale_succ]
      field_simp [ladderScale_ne s ℓ xp (sn x xp),nx] <;>ring
    · have M:=g.const_mul I
      simp only [mul_one] at M
      apply M.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with x xp
      have nx:(x:ℂ)≠0:=by exact_mod_cast xp.ne'
      rw [ladder,raisePair,ladderScale_succ]
      field_simp [ladderScale_ne s ℓ xp (sn x xp),nx] <;>ring

#print axioms ladderDatum_norm
#print axioms ladder_origin
#print axioms ladder_outgoing
end AdS5CFT4.Moduli.Absorb.Partial
