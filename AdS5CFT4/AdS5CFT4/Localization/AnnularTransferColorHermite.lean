import AdS5CFT4.Localization.AnnularTransferAndreief
/-! Independent actual Gaussian color-coordinate calculation.
The Hermitian linear and radial quadratic traces are genuinely first
and second Hermite chaos in the original N² coordinates. The following
finite-product proof computes their two-time responses independently
of the Cartan-Slater transfer. It also applies to any subset of color
coordinates without assuming independent trace observables. -/
open Real MeasureTheory Finset
noncomputable section
namespace AdS5CFT4.Localization.AnnularTransfer.Color
open SphereGaussianPair (P μ)
open SphereBridge (h)
variable {ι:Type*}[Fintype ι][DecidableEq ι]

def measure(ι:Type*)[Fintype ι]:Measure (ι→P):=Measure.pi (fun _=>μ)

theorem zero_h(x:ℝ):h 0 x=1:=by simp [SphereBridge.h]
def pairFactor(i j:ι)(n:ℕ)(r c:ℝ)(k:ι)(z:P):ℝ:=
    h (if k=i then n else 0) z.1*h (if k=j then n else 0) (r*z.1+c*z.2)

theorem factor_read(i j:ι)(n:ℕ)(r c:ℝ)(z:ι→P):
    (∏k,pairFactor i j n r c k (z k))=h n (z i).1*h n (r*(z j).1+c*(z j).2):=by
  unfold pairFactor
  rw [prod_mul_distrib]
  congr 1
  · rw [prod_eq_single i]
    · simp
    · intro k _ K;rw [if_neg K,zero_h]
    · simp
  · rw [prod_eq_single j]
    · simp
    · intro k _ K;rw [if_neg K,zero_h]
    · simp

theorem coordinate_i(i j:ι)(n:ℕ)(r c:ℝ):
    Integrable (fun z:ι→P=>h n (z i).1*h n (r*(z j).1+c*(z j).2)) (measure ι):=by
  simp_rw [←factor_read]
  exact Integrable.fintype_prod (f:=fun k=>pairFactor i j n r c k)
    (fun k=>SphereBridge.shifted_poly_i (hermiteR (if k=i then n else 0)) (hermiteR (if k=j then n else 0)) r c)

theorem coordinate_pair(i j:ι)(n:ℕ)(N:0<n)(r c:ℝ)(HR:r^2+c^2=1):
    (∫z:ι→P,h n (z i).1*h n (r*(z j).1+c*(z j).2) ∂measure ι)=
      if i=j then r^n*(n.factorial:ℝ) else 0:=by
  simp_rw [←factor_read]
  unfold measure
  rw [integral_fintype_prod_eq_prod]
  simp_rw [pairFactor,SphereBridge.hermite_pair_read _ _ r c HR]
  by_cases H:i=j
  · subst j
    rw [if_pos rfl,prod_eq_single i]
    · simp
    · intro k _ K
      rw [if_neg K,if_pos rfl,pow_zero,Nat.factorial_zero,Nat.cast_one,one_mul]
    · simp
  · rw [if_neg H]
    apply prod_eq_zero (mem_univ i)
    simp [H,N.ne']

def readL(S:Finset ι)(n:ℕ)(z:ι→P):ℝ:=∑i∈S,h n (z i).1
def readR(S:Finset ι)(n:ℕ)(r c:ℝ)(z:ι→P):ℝ:=∑i∈S,h n (r*(z i).1+c*(z i).2)

theorem measured_color(S:Finset ι)(n:ℕ)(N:0<n)(r c:ℝ)(HR:r^2+c^2=1):
    (∫z:ι→P,readL S n z*readR S n r c z ∂measure ι)=
      (S.card:ℝ)*r^n*(n.factorial:ℝ):=by
  unfold readL readR
  simp_rw [sum_mul,mul_sum]
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>coordinate_i i j n r c))]
  simp_rw [integral_finsetSum _ (fun j _=>coordinate_i _ j n r c),coordinate_pair _ _ n N r c HR]
  have H(i:ι)(I:i∈S):(∑j∈S,if i=j then r^n*(n.factorial:ℝ) else 0)=r^n*(n.factorial:ℝ):=by
    rw [sum_ite_eq,if_pos I]
  rw [sum_congr rfl H,sum_const,nsmul_eq_mul]
  ring

theorem h_two(x:ℝ):h 2 x=x^2-1:=by
  rw [show 2=0+2 by rfl,SphereBridge.h_recur,SphereBridge.h_one,zero_h]
  norm_num;ring

#print axioms measured_color
end AdS5CFT4.Localization.AnnularTransfer.Color
