import AdS5CFT4.Protected.SPORadialLaplacian
import AdS5CFT4.Protected.CubicShortRaiseParticle
/-! All radial levels of any homogeneous centered harmonic state
have their exact original Gaussian norm and are mutually
orthogonal across different radial levels, even at equal total
charge of different harmonic seeds. This does not assume that
the ordinary products of SPOs are mutually orthogonal. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge.RadialTower
open MvPolynomial Finset Complex
open AdS5CFT4.Protected.OneBridge
open AdS5CFT4.Protected.TraceSplit (lap centerDeriv)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarR)
open AdS5CFT4.Perturbative.BargmannTransport (inner_conj)
open scoped Classical ComplexConjugate
variable {N:ℕ}

def weight(N t k:ℕ):ℂ:=∏i∈range k,factor N t i
def realFactor(N t i:ℕ):ℝ:=2*(i+1)*((N:ℝ)^2-1+2*t+2*i)
def realWeight(N t k:ℕ):ℝ:=∏i∈range k,realFactor N t i

lemma weight_read(N t k:ℕ):weight N t k=(realWeight N t k:ℂ):=by
 unfold weight realWeight
 rw [Complex.ofReal_prod]
 apply prod_congr rfl
 intro i _
 simp [factor,realFactor]

lemma weight_closed(N t k:ℕ):realWeight N t k=
 (4:ℝ)^k*(k.factorial:ℝ)*(∏i∈range k,(((N:ℝ)^2-1)/2+t+i)):=by
 induction k with
 | zero=>simp [realWeight]
 | succ k ih=>
   rw [realWeight,prod_range_succ,←realWeight,ih,prod_range_succ,pow_succ,Nat.factorial_succ]
   unfold realFactor
   push_cast
   ring

lemma realFactor_pos(hN:2≤N)(t i:ℕ):0<realFactor N t i:=by
 have H:0<(N:ℝ)^2-1:=by nlinarith [show (2:ℝ)≤N by exact_mod_cast hN]
 unfold realFactor
 positivity
lemma realWeight_pos(hN:2≤N)(t k:ℕ):0<realWeight N t k:=prod_pos (fun i _=>realFactor_pos hN t i)

theorem actual_radial_equal_Gram(hN:0<N)(F G:P N){t:ℕ}
 (HG:G.IsHomogeneous t)(cG:centerDeriv G=0)(LG:lap G=0)(k:ℕ):
 Gaussian.inner (tower k F) (tower k G)=weight N t k*Gaussian.inner F G:=by
 induction k with
 | zero=>simp [tower_zero,weight]
 | succ k ih=>
   rw [tower_succ k F,lower2_adjoint hN,actual_centered_tower_lower hN G HG cG LG,inner_scalarR,ih]
   simp only [weight,prod_range_succ]
   ring

theorem actual_radial_orthogonal(hN:0<N)(F G:P N){s t:ℕ}
 (HF:F.IsHomogeneous s)(HG:G.IsHomogeneous t)(cF:centerDeriv F=0)(cG:centerDeriv G=0)
 (LF:lap F=0)(LG:lap G=0)(k l:ℕ)(hne:k≠l):
 Gaussian.inner (tower k F) (tower l G)=0:=by
 induction k generalizing l with
 | zero=>
   cases l with
   | zero=>simp at hne
   | succ l=>
      rw [tower_zero,←inner_conj,tower_succ l,lower2_adjoint hN]
      have K:lower2 F=0:=by unfold lower2;rw [LF,cF];simp [centerDeriv]
      rw [K]
      simp [Gaussian.inner_coeff]
 | succ k ih=>
   cases l with
   | zero=>
     rw [tower_succ,tower_zero,lower2_adjoint hN]
     have K:lower2 G=0:=by unfold lower2;rw [LG,cG];simp [centerDeriv]
     rw [K]
     simp [Gaussian.inner_coeff]
   | succ l=>
     rw [tower_succ k F,lower2_adjoint hN,actual_centered_tower_lower hN G HG cG LG,inner_scalarR,
       ih l (by omega),mul_zero]

theorem actual_SPO_radialNorm(hN:t≤N)(ht:3≤t)(k:ℕ):
 (Gaussian.inner (tower k (SingleParticle.projectedSingle N t)) (tower k (SingleParticle.projectedSingle N t))).re=
 (4:ℝ)^k*(k.factorial:ℝ)*(∏i∈range k,(((N:ℝ)^2-1)/2+t+i))*monicNorm N t:=by
 rw [actual_radial_equal_Gram (by omega) _ _ (SingleParticle.projected_homogeneous N t)
  (SingleParticle.projected_center_ground hN (by omega)) (SingleParticle.projected_lap_ground hN ht),
  weight_read,Complex.re_ofReal_mul,weight_closed]
 rfl

#print axioms actual_radial_equal_Gram
#print axioms actual_radial_orthogonal
#print axioms actual_SPO_radialNorm
end AdS5CFT4.Protected.OneBridge.RadialTower
