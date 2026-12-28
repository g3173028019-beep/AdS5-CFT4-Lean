import AdS5CFT4.Perturbative.CuspLadderRung

/-! Actual separation calculation for the mixed logarithmic
time differential equation. y=(T+S)/2, x=T−S. The increasing
branch exp(Ωy) corresponds to the positive ladder-growth
exponent (physical cusp sign is −Ω). -/
noncomputable section
namespace AdS5CFT4.Perturbative.CuspLadder
open Real

def separate(Ω:ℝ)(ψ:ℝ→ℝ)(T S:ℝ):ℝ:=
  exp (Ω*(T+S)/2)*ψ (T-S)

theorem expT_jet(Ω T S:ℝ):
    HasDerivAt (fun t:ℝ=>exp (Ω*(t+S)/2)) ((Ω/2)*exp (Ω*(T+S)/2)) T:=by
  have D:HasDerivAt (fun t:ℝ=>Ω*(t+S)/2) (Ω/2) T:=by
    convert (((hasDerivAt_id T).add_const S).const_mul Ω).div_const 2 using 1
    all_goals first | rfl | (funext x; simp only [id]; ring) | ring
  convert D.exp using 1 <;>ring

theorem expS_jet(Ω T S:ℝ):
    HasDerivAt (fun s:ℝ=>exp (Ω*(T+s)/2)) ((Ω/2)*exp (Ω*(T+S)/2)) S:=by
  have D:HasDerivAt (fun s:ℝ=>Ω*(T+s)/2) (Ω/2) S:=by
    convert (((hasDerivAt_id S).const_add T).const_mul Ω).div_const 2 using 1
    all_goals first | rfl | (funext x; simp only [id]; ring) | ring
  convert D.exp using 1 <;>ring

theorem separate_first(Ω T S:ℝ)(ψ ψ1:ℝ→ℝ)
    (D:∀x,HasDerivAt ψ (ψ1 x) x):
    HasDerivAt (fun t=>separate Ω ψ t S)
      (exp (Ω*(T+S)/2)*((Ω/2)*ψ (T-S)+ψ1 (T-S))) T:=by
  have A:HasDerivAt (fun t:ℝ=>ψ (t-S)) (ψ1 (T-S)) T:=by
    simpa only [Function.comp_def,id,mul_one] using (D (T-S)).comp T ((hasDerivAt_id T).sub_const S)
  unfold separate
  convert (expT_jet Ω T S).mul A using 1 <;> (try simp only [Pi.mul_apply]) <;>ring

theorem separate_mixed(Ω T S:ℝ)(ψ ψ1 ψ2:ℝ→ℝ)
    (D:∀x,HasDerivAt ψ (ψ1 x) x)
    (DD:∀x,HasDerivAt ψ1 (ψ2 x) x):
    HasDerivAt (fun s=>deriv (fun t=>separate Ω ψ t s) T)
      (exp (Ω*(T+S)/2)*((Ω^2/4)*ψ (T-S)-ψ2 (T-S))) S:=by
  have E:(fun s=>deriv (fun t=>separate Ω ψ t s) T)=
      (fun s=>exp (Ω*(T+s)/2)*((Ω/2)*ψ (T-s)+ψ1 (T-s))):=by
    funext s;exact (separate_first Ω T s ψ ψ1 D).deriv
  rw [E]
  have A:HasDerivAt (fun s:ℝ=>ψ (T-s)) (-ψ1 (T-S)) S:=by
    simpa only [Function.comp_def,id,mul_neg,mul_one] using (D (T-S)).comp S ((hasDerivAt_id S).const_sub T)
  have B:HasDerivAt (fun s:ℝ=>ψ1 (T-s)) (-ψ2 (T-S)) S:=by
    simpa only [Function.comp_def,id,mul_neg,mul_one] using (DD (T-S)).comp S ((hasDerivAt_id S).const_sub T)
  convert (expS_jet Ω T S).mul ((A.const_mul (Ω/2)).add B) using 1 <;>simp only [Pi.add_apply,Pi.mul_apply] <;>ring

def schrodinger(κ φ:ℝ)(ψ:ℝ→ℝ)(x:ℝ):ℝ:=
  -deriv (deriv ψ) x-kernel κ φ (x,0)*ψ x

theorem actual_separation(κ φ Ω T S:ℝ)(ψ ψ1 ψ2:ℝ→ℝ)
    (D:∀x,HasDerivAt ψ (ψ1 x) x)
    (DD:∀x,HasDerivAt ψ1 (ψ2 x) x):
    deriv (fun s=>deriv (fun t=>separate Ω ψ t s) T) S=
      kernel κ φ (T,S)*separate Ω ψ T S ↔
      schrodinger κ φ ψ (T-S)=-(Ω^2/4)*ψ (T-S):=by
  have E:deriv ψ=ψ1:=by funext x;exact (D x).deriv
  have F:deriv ψ1=ψ2:=by funext x;exact (DD x).deriv
  rw [(separate_mixed Ω T S ψ ψ1 ψ2 D DD).deriv]
  unfold schrodinger separate
  rw [E,F]
  have K:kernel κ φ (T-S,0)=kernel κ φ (T,S):=by simp [kernel]
  rw [K]
  constructor
  · intro H
    have A:=mul_left_cancel₀ (Real.exp_pos (Ω*(T+S)/2)).ne'
      (show exp (Ω*(T+S)/2)*(Ω^2/4*ψ (T-S)-ψ2 (T-S))=
        exp (Ω*(T+S)/2)*(kernel κ φ (T,S)*ψ (T-S)) by rw [H];ring)
    linarith
  · intro H
    linear_combination exp (Ω*(T+S)/2)*H

#print axioms separate_mixed
#print axioms actual_separation
end AdS5CFT4.Perturbative.CuspLadder
