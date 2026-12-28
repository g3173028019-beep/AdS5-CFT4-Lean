import AdS5CFT4.Moduli.D3RoundFrame
import AdS5CFT4.Moduli.D3GlobalProfile

/-! Ricci tensor with the round S³ frame's actual noncommutation term
−Cˡ_kb Γᵏ_la. Omitting that term would change the constant-curvature
contribution and the Hawking–Page crossing. -/
noncomputable section
namespace AdS5CFT4.Moduli.Global
open Black Black.Ix Filter
open scoped BigOperators

def roundRicci (F : ℝ→ℝ) (u : ℝ) (a b : Ix) := sum5 (fun k ↦
  coordPartial k (fun t ↦ roundConnection F t k b a) u -
  coordPartial b (fun t ↦ roundConnection F t k k a) u +
  sum5 (fun l ↦ roundConnection F u k k l*roundConnection F u l b a -
    roundConnection F u k b l*roundConnection F u l k a -
    bracketCoeff l k b * roundConnection F u k l a))

def roundCorrection : Ix→Ix→ℝ | x i,x j => if i=j then 2 else 0 | _,_=>0

private theorem repeat_eps (a b : Fin 3) :
    AdS4CFT3.OneLoop.Frame.eps a a b=0 ∧ AdS4CFT3.OneLoop.Frame.eps a b a=0 ∧
    AdS4CFT3.OneLoop.Frame.eps b a a=0 := by
  fin_cases a <;> fin_cases b <;> norm_num [AdS4CFT3.OneLoop.Frame.eps]

set_option maxHeartbeats 900000 in
theorem round_Ricci_components {f d : ℝ→ℝ} {u dd : ℝ} (hu : 0<u)
    (hf : ∀t>0,HasDerivAt f (d t) t) (hd : HasDerivAt d dd u) (a b : Ix) :
    roundRicci f u a b = ricciComp 1 u (f u) (d u) dd a b+roundCorrection a b := by
  unfold roundRicci coordPartial
  simp only [round_derivative hu hf hd,round_components hu (hf _ hu)]
  rcases a with (_|_|i) <;> rcases b with (_|_|j) <;>
    simp [sum5,roundCorrection,ricciComp,symbols,symbolsJet,angular,bracketCoeff,ite_mul,mul_ite,
      (repeat_eps _ _).1,(repeat_eps _ _).2.1,(repeat_eps _ _).2.2]
  all_goals try fin_cases i
  all_goals try fin_cases j
  all_goals norm_num [Fin.sum_univ_three,AdS4CFT3.OneLoop.Frame.eps]
  all_goals field_simp [hu.ne'] <;> ring

/-- Valid both at a positive-radius bolt and away from it in the smooth
Lorentzian ingoing chart. m=0 is *also* a solution (thermal AdS). -/
theorem global_and_thermal_Einstein {L u : ℝ} (hL : 0<L) (hu : 0<u) (m : ℝ) (a b : Ix) :
    roundRicci (F L m) u a b=(-4/L^2)*metric 1 u (F L m u) a b := by
  rw [round_Ricci_components hu (fun _ ht ↦ dF L m ht) (ddF L m hu)]
  cases a <;> cases b <;> simp [ricciComp,roundCorrection,metric,F,FD,FDD,mul_ite]
  all_goals try split_ifs
  all_goals field_simp [hL.ne',hu.ne'] <;> ring

/-- Scalar curvature from the verified inverse and Ricci components. -/
def Rscalar (L m u : ℝ) := sum5 (fun a ↦ sum5 (fun b ↦
  inverse 1 u (F L m u) a b * roundRicci (F L m) u b a))

theorem scalar_on_shell {L u : ℝ} (hL : 0<L) (hu : 0<u) (m : ℝ) :
    Rscalar L m u = -20/L^2 := by
  unfold Rscalar
  simp only [global_and_thermal_Einstein hL hu]
  simp [sum5,inverse,metric,mul_ite,ite_mul]
  field_simp [hu.ne',hL.ne']
  <;> ring

#print axioms global_and_thermal_Einstein
#print axioms scalar_on_shell
end AdS5CFT4.Moduli.Global
