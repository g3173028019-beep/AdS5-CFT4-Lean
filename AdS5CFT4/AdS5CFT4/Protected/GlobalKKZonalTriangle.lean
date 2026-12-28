import AdS5CFT4.Protected.GlobalCylinderAngularNorm
/-! Actual S³ zonal triple overlap and triangle selection, using
the very same normalized physical angular modes as global KG.
This verifies the angular parity/triangle hypothesis of the radial
resonant theorem for the entire zonal sector, not just l=0. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalCylinder
open Finset Real MeasureTheory
open scoped BigOperators Interval

lemma gegenOne_tensor_step(a:ℕ)(h:0<a)(t:ℝ):
 2*t*gegenOne a t=gegenOne (a+1) t+gegenOne (a-1) t:=by
 obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero h.ne'
 simp only [gegenOne,Nat.succ_eq_add_one,Nat.add_sub_cancel]
 ring

/-- The genuine angular word product is the complete set of
allowed triangle degrees. This is a polynomial identity for all
real t, not a postulated representation selection rule. -/
theorem zonal_product(a b:ℕ)(h:b≤a)(t:ℝ):
 gegenOne a t*gegenOne b t=∑j∈range (b+1),gegenOne (a+b-2*j) t:=by
 induction b using Nat.twoStepInduction with
 | zero=>simp [gegenOne]
 | one=>
   simp only [gegenOne,Finset.sum_range_succ,sum_range_zero,zero_add,Nat.mul_zero,Nat.sub_zero,Nat.mul_one]
   rw [show a+1-2=a-1 by omega,←gegenOne_tensor_step a (by omega)]
   ring
 | more n ih₀ ih₁=>
   have H₀:=ih₀ (by omega)
   have H₁:=ih₁ (by omega)
   change gegenOne a t*(2*t*gegenOne (n+1) t-gegenOne n t)=_
   rw [mul_sub,show gegenOne a t*(2*t*gegenOne (n+1) t)=2*t*(gegenOne a t*gegenOne (n+1) t) by ring,H₁,H₀,mul_sum]
   have E:(∑j∈range (n+1+1),2*t*gegenOne (a+(n+1)-2*j) t)=
     ∑j∈range (n+1+1),(gegenOne (a+(n+2)-2*j) t+gegenOne (a+n-2*j) t):=by
     apply sum_congr rfl
     intro j hj
     simp only [mem_range] at hj
     rw [gegenOne_tensor_step _ (by omega),
       show a+(n+1)-2*j+1=a+(n+2)-2*j by omega,
       show a+(n+1)-2*j-1=a+n-2*j by omega]
   rw [E,sum_add_distrib,sum_range_succ (fun j=>gegenOne (a+n-2*j) t)]
   rw [sum_range_succ (fun j=>gegenOne (a+(n+2)-2*j) t) (n+2)]
   have V:a+n-2*(n+1)=a+(n+2)-2*(n+2):=by omega
   rw [V]
   ring

def angularTriple(a b c:ℕ):ℝ:=
 4*π*(∫θ in (0:ℝ)..π,gegenOne a (cos θ)*gegenOne b (cos θ)*gegenOne c (cos θ)*sin θ^2)

theorem actual_angular_triple(a b c:ℕ)(h:b≤a):
 angularTriple a b c=∑j∈range (b+1),chartGram (a+b-2*j) c:=by
 have E:(fun θ:ℝ=>gegenOne a (cos θ)*gegenOne b (cos θ)*gegenOne c (cos θ)*sin θ^2) =
  fun θ=>∑j∈range (b+1),gegenOne (a+b-2*j) (cos θ)*gegenOne c (cos θ)*sin θ^2:=by
   funext θ
   rw [zonal_product a b h,Finset.sum_mul,Finset.sum_mul]
 unfold angularTriple chartGram
 rw [E,intervalIntegral.integral_finsetSum,mul_sum]
 intro j hj
 apply Continuous.intervalIntegrable
 exact (((gegenOne_cont _).comp continuous_cos).mul ((gegenOne_cont _).comp continuous_cos)).mul (continuous_sin.pow 2)

theorem true_nonzero_triangle(a b c:ℕ)(h:b≤a)(hn:angularTriple a b c≠0):
 ∃u≤b,a+b=c+2*u:=by
 by_contra H
 apply hn
 rw [actual_angular_triple a b c h]
 apply sum_eq_zero
 intro j hj
 rw [actual_angular_norm,if_neg]
 intro E
 have J:j≤b:=by simpa using hj
 exact H ⟨j,J,by omega⟩

#print axioms zonal_product
#print axioms actual_angular_triple
#print axioms true_nonzero_triangle
end AdS5CFT4.Protected.GlobalCylinder
