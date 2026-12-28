import AdS5CFT4.SUSY.SurfaceNormalDBI
/-! Four real normal fields have the original quadratic density
Σ[(∂X)²−X²] times a common positive coefficient. Its actual
local variation is below. The usual integration-by-parts KG
reading in the fixed AdS3×S1 background is made explicit.
Circle modes are periodic integer n, giving dimensionless
mass n²−1 in units of the induced radius. Boundary dimensions
are the standard Dirichlet branch; n=0 saturates the BF bound
and additionally has a logarithmic radial solution. -/
noncomputable section
open Real Matrix BigOperators
namespace AdS5CFT4.SUSY.SurfaceNormal
open AdS5CFT4.Moduli.CoulombDilaton (η)
def variationSlope(x y:X)(p q:Jets):ℝ:=
 2*(∑i:Fin 4,AdS5CFT4.Moduli.CoulombDilaton.sign i*dot (p i) (q i))-2*dot x y
theorem actual_quadratic_variation(x y:X)(p q:Jets):
 HasDerivAt (fun t:ℝ=>kinetic (fun a=>x a+t*y a) (fun i a=>p i a+t*q i a))
    (variationSlope x y p q) 0:=by
 have H(i:Fin 4):HasDerivAt (fun t:ℝ=>dot (fun a=>p i a+t*q i a) (fun a=>p i a+t*q i a))
    (2*dot (p i) (q i)) 0:=dot_path (p i) (q i)
 have E:=HasDerivAt.fun_sum (u:=Finset.univ)
   (fun i (_:i∈(Finset.univ:Finset (Fin 4)))=>(H i).const_mul (AdS5CFT4.Moduli.CoulombDilaton.sign i))
 have J:=E.fun_sub (dot_path x y)
 apply J.congr_deriv
 unfold variationSlope
 rw [Finset.mul_sum]
 congr 1
 apply Finset.sum_congr rfl;intro i _;ring

def modeCos(n:ℤ)(ψ:ℝ):ℝ:=cos ((n:ℝ)*ψ)
def modeSin(n:ℤ)(ψ:ℝ):ℝ:=sin ((n:ℝ)*ψ)
lemma cos_jet(n:ℤ)(ψ:ℝ):HasDerivAt (modeCos n) (-(n:ℝ)*modeSin n ψ) ψ:=by
 have E:HasDerivAt (fun t:ℝ=>(n:ℝ)*t) (n:ℝ) ψ:=by simpa using (hasDerivAt_id' ψ).const_mul (n:ℝ)
 unfold modeCos
 apply E.cos.congr_deriv
 unfold modeSin
 ring
lemma sin_jet(n:ℤ)(ψ:ℝ):HasDerivAt (modeSin n) ((n:ℝ)*modeCos n ψ) ψ:=by
 have E:HasDerivAt (fun t:ℝ=>(n:ℝ)*t) (n:ℝ) ψ:=by simpa using (hasDerivAt_id' ψ).const_mul (n:ℝ)
 unfold modeSin
 apply E.sin.congr_deriv
 unfold modeCos
 ring
lemma cosine_second(n:ℤ)(ψ:ℝ):HasDerivAt (fun t=>deriv (modeCos n) t) (-(n:ℝ)^2*modeCos n ψ) ψ:=by
 have E:(fun t=>deriv (modeCos n) t)=fun t=>-(n:ℝ)*modeSin n t:=funext fun t=>(cos_jet n t).deriv
 rw [E]
 apply ((sin_jet n ψ).const_mul (-(n:ℝ))).congr_deriv
 ring
lemma sine_second(n:ℤ)(ψ:ℝ):HasDerivAt (fun t=>deriv (modeSin n) t) (-(n:ℝ)^2*modeSin n ψ) ψ:=by
 have E:(fun t=>deriv (modeSin n) t)=fun t=>(n:ℝ)*modeCos n t:=funext fun t=>(sin_jet n t).deriv
 rw [E]
 apply ((cos_jet n ψ).const_mul (n:ℝ)).congr_deriv
 ring
def massSq(n:ℤ):ℝ:=(n:ℝ)^2-1
theorem cosine_KK(n:ℤ)(ψ:ℝ):
 -(deriv (fun t=>deriv (modeCos n) t) ψ)-modeCos n ψ=massSq n*modeCos n ψ:=by
 rw [(cosine_second n ψ).deriv,massSq];ring
theorem sine_KK(n:ℤ)(ψ:ℝ):
 -(deriv (fun t=>deriv (modeSin n) t) ψ)-modeSin n ψ=massSq n*modeSin n ψ:=by
 rw [(sine_second n ψ).deriv,massSq];ring
theorem BF_stable(n:ℤ):(-1:ℝ) ≤ massSq n:=by unfold massSq;linarith [sq_nonneg (n:ℝ)]
theorem BF_exact(n:ℤ):massSq n= -1↔n=0:=by
 unfold massSq
 constructor
 · intro h
   have E:(n:ℝ)^2=0:=by linarith
   have Z:(n:ℝ)=0:=by
    by_contra hn;exact (pow_ne_zero 2 hn) E
   exact_mod_cast Z
 · rintro rfl;norm_num
def dimension(n:ℤ):ℝ:=1+|(n:ℝ)|
theorem Dirichlet_dimension(n:ℤ)(d:ℝ)(h:1≤d):
 d*(d-2)=massSq n↔d=dimension n:=by
 unfold massSq dimension
 have H:0≤d-1:=sub_nonneg.mpr h
 have K:0≤|(n:ℝ)|:=abs_nonneg _
 have E:|(n:ℝ)|^2=(n:ℝ)^2:=sq_abs _
 constructor
 · intro F
   have J:(d-1)^2=|(n:ℝ)|^2:=by nlinarith
   have G: d-1=|(n:ℝ)|:=(sq_eq_sq₀ H K).mp J
   linarith
 · intro h;rw [h];nlinarith
#print axioms actual_quadratic_variation
#print axioms cosine_KK
#print axioms sine_KK
#print axioms BF_exact
#print axioms Dirichlet_dimension
end AdS5CFT4.SUSY.SurfaceNormal
