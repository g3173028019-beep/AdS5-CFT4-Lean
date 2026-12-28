import AdS5CFT4.Gauge.MarginalFGAction
/-! The forced leading and logarithmic scalar profiles. The
controlled remainder is a hypothesis on the actual scaled KG
residual beyond the stored FG jets, not a claim that arbitrary
local data have a global Einstein-scalar solution. The same
quadratic action log density is reduced by an actually
differentiated local spatial total divergence. -/
noncomputable section
namespace AdS5CFT4.Gauge.MarginalFG
open Real Matrix Filter Finset
open AdS5CFT4.Protected.PBH (B X M shift Dx)
open scoped Topology BigOperators
theorem actual_angular_small_remainder(C0 C2:DensityJet)(a b ell:ScalarJet)(x:X):
    Tendsto (fun z=>angularRemainder C0 C2 a b ell x z/z^2) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have Z:=plain_square_limit
  have L:=z2_log_zero
  have F:=((Z.const_mul (scalarDiv C0 b x+scalarDiv C2 a x)).add
    (L.const_mul (scalarDiv C0 ell x))).add
      (Z.mul ((Z.const_mul (scalarDiv C2 b x)).add (L.const_mul (scalarDiv C2 ell x))))
  simp only [mul_zero,zero_add,add_zero] at F
  apply F.congr'
  filter_upwards [self_mem_nhdsWithin] with z zp
  have zp0:0<z:=zp
  unfold angularRemainder
  field_simp [zp0.ne']
  <;>ring
/-- Leading normal-frame equation D0=□s. A regular FG family
has a controlled vanishing remainder at the displayed scaled
order. All the explicit log terms of the truncated angular
jet were computed separately. -/
theorem actual_KG_coefficient(C0 C2:DensityJet)(s a b ell:ScalarJet)(v:X→ℝ)
    (rem:X→ℝ→ℝ)(R:∀x,Tendsto (rem x) (𝓝[>] (0:ℝ)) (𝓝 0))
    (eq:∀x,∀ᶠ z:ℝ in 𝓝[>] 0,z*deriv (flux (a.f x) (b.f x) (ell.f x) (v x)) z+
      scalarDiv (densityProfile C0 C2 z) (profileJet s a b ell z) x/z^2+rem x z=0):
    ∀x,a.f x=scalarDiv C0 s x/4∧ell.f x= -(scalarDiv C0 a x+scalarDiv C2 s x)/4:=by
  intro x
  let r:=fun z=>angularRemainder C0 C2 a b ell x z/z^2+rem x z
  have LR:Tendsto r (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa using (actual_angular_small_remainder C0 C2 a b ell x).add (R x)
  apply actual_massless_log_coefficients (a.f x) (b.f x) (ell.f x) (v x)
    (scalarDiv C0 s x) (scalarDiv C0 a x+scalarDiv C2 s x) r LR
  filter_upwards [eq x,self_mem_nhdsWithin] with z h zp
  have zp0:0<z:=zp
  rw [actual_angular_profile] at h
  unfold r
  field_simp [zp0.ne'] at h ⊢
  linear_combination h
theorem actual_derivative_from_leading(C0:DensityJet)(s a lap:ScalarJet)
    (L:∀x,lap.f x=scalarDiv C0 s x)
    (A:∀x,a.f x=scalarDiv C0 s x/4):
    (∀x i,a.grad x i=lap.grad x i/4)∧(∀x i j,a.hess x i j=lap.hess x i j/4):=by
  have G(x:X)(i:B):a.grad x i=lap.grad x i/4:=by
    have F:(fun t=>a.f (shift x i t))=(fun t=>lap.f (shift x i t)/4):=funext (fun t=>by rw [A,L])
    rw [←(a.first x i).deriv,F,((lap.first x i).div_const 4).deriv]
  refine ⟨G,?_⟩
  intro x i j
  have F:(fun t=>a.grad (shift x i t) j)=(fun t=>lap.grad (shift x i t) j/4):=funext (fun t=>G _ _)
  rw [←(a.second x i j).deriv,F,((lap.second x i j).div_const 4).deriv]
theorem actual_log_is_Paneitz(C0 C2:DensityJet)(s a b ell lap:ScalarJet)(v:X→ℝ)
    (L:∀x,lap.f x=scalarDiv C0 s x)
    (rem:X→ℝ→ℝ)(R:∀x,Tendsto (rem x) (𝓝[>] (0:ℝ)) (𝓝 0))
    (eq:∀x,∀ᶠ z:ℝ in 𝓝[>] 0,z*deriv (flux (a.f x) (b.f x) (ell.f x) (v x)) z+
      scalarDiv (densityProfile C0 C2 z) (profileJet s a b ell z) x/z^2+rem x z=0):
    ∀x,a.f x=lap.f x/4∧ell.f x= -Paneitz C0 C2 s lap x/16:=by
  have C:=actual_KG_coefficient C0 C2 s a b ell v rem R eq
  have A:=actual_derivative_from_leading C0 s a lap L (fun x=>(C x).1)
  intro x
  refine ⟨by rw [L];exact (C x).1,?_⟩
  rw [(C x).2,actual_Paneitz_coeff C0 C2 s a lap x A.1 A.2]
  ring
def divProduct(C:DensityJet)(a s:ScalarJet)(x:X):ℝ:=
    ∑i:B,Dx (fun y=>a.f y*scalarFlux C s y i) x i
theorem true_divProduct(C:DensityJet)(a s:ScalarJet)(x:X):
    divProduct C a s x=a.f x*scalarDiv C s x+
      ∑i:B,∑j:B,a.grad x i*C.C x i j*s.grad x j:=by
  unfold divProduct
  have E(i:B):HasDerivAt (fun t=>scalarFlux C s (shift x i t) i)
      (∑j:B,(C.dC x i i j*s.grad x j+C.C x i j*s.hess x i j)) 0:=by
    unfold scalarFlux
    simp_rw [actual_grad_slot]
    simpa [shift0,Pi.mul_apply] using (HasDerivAt.fun_sum (u:=univ)
      (fun (j:B) _=>(C.first x i i j).mul (s.second x i j)))
  have P(i:B):Dx (fun y=>a.f y*scalarFlux C s y i) x i=
      a.grad x i*scalarFlux C s x i+a.f x*Dx (fun y=>scalarFlux C s y i) x i:=by
    unfold Dx
    rw [(E i).deriv]
    simpa only [shift0,Pi.mul_apply] using ((a.first x i).fun_mul (E i)).deriv
  simp_rw [P,scalarDiv,Finset.mul_sum,scalarFlux,actual_grad_slot,sum_add_distrib]
  rw [add_comm]
  congr 1
  apply sum_congr rfl;intro i _
  rw [Finset.mul_sum]
  apply sum_congr rfl;intro j _;ring
def paneitzEnergy(Ric:M)(lap:ℝ)(p:B→ℝ):ℝ:=
    lap^2-2*bilinear (fun i j=>Ric i j-Ric.trace/3*(1:M) i j) p p
theorem actual_local_log_density(Ric:M)(C0:DensityJet)(s a:ScalarJet)(x:X)
    (N:C0.C x=1)(A:a.f x=scalarDiv C0 s x/4):
    4*(a.f x)^2+2*dot (s.grad x) (a.grad x)+bilinear (W2 Ric) (s.grad x) (s.grad x)-
      2*divProduct C0 a s x= -paneitzEnergy Ric (scalarDiv C0 s x) (s.grad x)/4:=by
  rw [true_divProduct,N,bilinear, A]
  unfold paneitzEnergy
  have E:
    (∑i:B,∑j:B,a.grad x i*(1:M) i j*s.grad x j)=dot (a.grad x) (s.grad x):=by
      simp [dot,Matrix.one_apply,Fin.sum_univ_four]
  rw [E,dot_symm (a.grad x) (s.grad x)]
  simp_rw [W2_actual_curvature]
  unfold bilinear
  simp only [Fin.sum_univ_four]
  ring
#print axioms actual_KG_coefficient
#print axioms actual_log_is_Paneitz
#print axioms actual_local_log_density
end AdS5CFT4.Gauge.MarginalFG
