import AdS5CFT4.Protected.CartanAnomalyWeights
/-! Genuine four-dimensional N=4 adjoint Weyl charge trace integrated
over a compact negatively curved Riemann surface (Benini–Bobev,
arXiv:1302.4451v2 §3, (3.1)–(3.9)). The four gaugini are in the 4bar
for this 2d orientation. Their weights are minus the previously
derived physical SO(2)^3 weights of the 4, rather than an independent
guess for 2d charges. The Riemann–Roch/Dirac index and 2d
superconformal Ward factor c_R=3 Tr(γ³ R²) are inputs. No nonperturbative
existence of the infrared SCFT is assumed as a mathematical theorem. -/
noncomputable section
namespace AdS5CFT4.Gauge.TwistedMagnetic.Anomaly
open Matrix Real
open AdS5CFT4.Protected.Cartan
open scoped BigOperators
def equalTwist : ThreeR:=fun _=>1/3
def trial (x y:ℝ):ThreeR:=![x,y,2-x-y]
def leftWeights (a:ThreeR)(i:Fin 4):ℝ:= -weights a i
/-- Opposite chirality convention: F=−a ω_Σ, so the integrated
Dirac index is −η * (4bar weight). -/
def diracIndex (η:ℝ)(a:ThreeR)(i:Fin 4):ℝ:= -η*leftWeights a i

theorem supercharge_twist (a:ThreeR):
    weights a 0=1/2 ↔ a 0+a 1+a 2=1:=by
  simp [weights];constructor <;>intro H <;>linarith

theorem actual_equal_indices (η:ℝ):
    diracIndex η equalTwist= ![η/2,-η/6,-η/6,-η/6]:=by
  funext i;fin_cases i <;>norm_num [diracIndex,leftWeights,weights,equalTwist] <;>ring

def traceRR (η:ℝ)(d:ℕ)(a b c:ThreeR):ℝ:=
    ∑i:Fin d×Fin 4,diracIndex η a i.2*leftWeights b i.2*leftWeights c i.2

theorem integrated_mixed_trace (η:ℝ)(d:ℕ)(a b c:ThreeR):
    traceRR η d a b c=η*d*mixed a b c/2:=by
  have J:(∑i:Fin 4,diracIndex η a i*leftWeights b i*leftWeights c i)=η*(mixed a b c/2):=by
    rw [←mixed_trace]
    rw [Finset.mul_sum];apply Finset.sum_congr rfl
    intro i _;unfold diracIndex leftWeights;ring
  rw [traceRR,Fintype.sum_prod_type]
  simp only [J,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring

def gravitationalIndex (η:ℝ)(d:ℕ)(a:ThreeR):ℝ:=
    ∑i:Fin d×Fin 4,diracIndex η a i.2
theorem no_gravitational_anomaly (η:ℝ)(d:ℕ)(a:ThreeR):
    gravitationalIndex η d a=0:=by
  have J:(∑i:Fin 4,diracIndex η a i)=0:=by
    simp only [diracIndex,leftWeights,neg_mul_neg,←Finset.mul_sum,AdS5CFT4.Protected.Cartan.trace_zero,mul_zero]
  rw [gravitationalIndex,Fintype.sum_prod_type]
  simp [J]

def cTrial (η:ℝ)(d:ℕ)(a:ThreeR)(x y:ℝ):ℝ:=3*traceRR η d a (trial x y) (trial x y)
theorem trial_supercharge_unit (x y:ℝ):weights (trial x y) 0=1:=by
  simp [weights,trial] <;>ring

theorem equal_cTrial (η:ℝ)(d:ℕ)(x y:ℝ):
    cTrial η d equalTwist x y=η*d*(x*y+x*(2-x-y)+y*(2-x-y)):=by
  rw [cTrial,integrated_mixed_trace]
  norm_num [equalTwist,trial,mixed];ring

theorem equal_max_gap (η:ℝ)(d:ℕ)(x y:ℝ):
    4*η*d/3-cTrial η d equalTwist x y=
      η*d/2*((x-2/3)^2+(y-2/3)^2+(x+y-4/3)^2):=by
  rw [equal_cTrial];ring

theorem exact_maximum {η:ℝ}{d:ℕ}(hη:0<η)(hd:0<d)(x y:ℝ):
    cTrial η d equalTwist x y≤4*η*d/3 ∧
    (cTrial η d equalTwist x y=4*η*d/3 ↔ x=2/3∧y=2/3):=by
  have E:=equal_max_gap η d x y
  have h:0<η*(d:ℝ)/2:=by positivity
  constructor
  · have P:0≤η*(d:ℝ)/2*((x-2/3)^2+(y-2/3)^2+(x+y-4/3)^2):=by positivity
    linarith
  · constructor
    · intro H
      rw [H,sub_self] at E
      have Z:((x-2/3)^2+(y-2/3)^2+(x+y-4/3)^2)=0:=by
        rcases mul_eq_zero.mp E.symm with h0|h0
        · exact (h.ne' h0).elim
        · exact h0
      constructor <;>nlinarith [sq_nonneg (x-2/3),sq_nonneg (y-2/3),sq_nonneg (x+y-4/3)]
    · rintro ⟨rfl,rfl⟩
      rw [equal_cTrial];ring

theorem true_trial_derivatives (η:ℝ)(d:ℕ)(x y:ℝ):
    HasDerivAt (fun t=>cTrial η d equalTwist t y) (η*d*(2-2*x-y)) x ∧
    HasDerivAt (fun t=>cTrial η d equalTwist x t) (η*d*(2-x-2*y)) y:=by
  simp_rw [equal_cTrial]
  constructor
  · have D:=(((hasDerivAt_id' x).mul_const y).add
       ((hasDerivAt_id' x).mul (((hasDerivAt_id' x).const_sub 2).sub_const y))).add
       ((((hasDerivAt_id' x).const_sub 2).sub_const y).const_mul y)
    apply (D.const_mul (η*d)).congr_deriv
    ring
  · have D:=(((hasDerivAt_id' y).const_mul x).add
       (((hasDerivAt_id' y).const_sub (2-x)).const_mul x)).add
       ((hasDerivAt_id' y).mul ((hasDerivAt_id' y).const_sub (2-x)))
    apply (D.const_mul (η*d)).congr_deriv
    ring

theorem true_su_central (η:ℝ)(N:ℕ)(hN:0<N):
    cTrial η (AdS5CFT4.Gauge.Anomaly.adjointDim N) equalTwist (2/3) (2/3)=4*η*((N:ℝ)^2-1)/3:=by
  have E:((AdS5CFT4.Gauge.Anomaly.adjointDim N:ℕ):ℝ)+1=(N:ℝ)^2:=by
    exact_mod_cast AdS5CFT4.Gauge.Anomaly.actual_adjoint_rank N hN
  have Q:=equal_cTrial η (AdS5CFT4.Gauge.Anomaly.adjointDim N) (2/3) (2/3)
  rw [Q]
  linear_combination (norm:=ring_nf) 4*η/3*E

/-- For equal twist the global flux condition requires g−1 divisible
by three. In that allowed family the true indices are integral. -/
def eta (k:ℕ):ℝ:=6*k -- genus=1+3k
theorem equal_integral_indices (k:ℕ):
    diracIndex (eta k) equalTwist= ![(3*(k:ℝ)),-(k:ℝ),-(k:ℝ),-(k:ℝ)]:=by
  rw [actual_equal_indices]
  funext i;fin_cases i <;>norm_num [eta] <;>ring
theorem equal_flux_quantized (k:ℕ)(p:Fin 3):
    -eta k*equalTwist p=((-2*(k:ℤ):ℤ):ℝ):=by
  unfold eta equalTwist;push_cast;ring
#print axioms integrated_mixed_trace
#print axioms no_gravitational_anomaly
#print axioms exact_maximum
#print axioms true_trial_derivatives
#print axioms true_su_central
#print axioms equal_integral_indices
#print axioms equal_flux_quantized
end AdS5CFT4.Gauge.TwistedMagnetic.Anomaly
