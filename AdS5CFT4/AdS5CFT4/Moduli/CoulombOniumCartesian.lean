import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! Selected leading nonrelativistic Coulomb two-body Hamiltonian.
Derive the actual three-dimensional Cartesian Laplacian of the
hydrogenic radial ground profile away from the coincidence origin.
This does not assert stability of a full relativistic W-anti-W state. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombOnium
open Real Filter Finset
open scoped BigOperators Topology
abbrev Space:=EuclideanSpace ℝ (Fin 3)
def radSq(x:Space):ℝ:=∑i:Fin 3,(x i)^2
def radius(x:Space):ℝ:=sqrt (radSq x)
def axis(i:Fin 3):Space:=WithLp.toLp 2 (fun j:Fin 3=>if j=i then 1 else 0)
lemma radius_norm(x:Space):radius x=‖x‖:=by
 unfold radius radSq
 rw [←EuclideanSpace.real_norm_sq_eq,Real.sqrt_sq (norm_nonneg _)]
lemma radius_pos{x:Space}(hx:x≠0):0<radius x:=by rw [radius_norm];exact norm_pos_iff.mpr hx
theorem radSq_line(x:Space)(i:Fin 3)(t:ℝ):
 radSq (x+t•axis i)=radSq x+2*t*x i+t^2:=by
 unfold radSq
 change (∑j:Fin 3,(x j+t*(if j=i then (1:ℝ) else 0))^2)=_
 have E(j:Fin 3):(x j+t*(if j=i then (1:ℝ) else 0))^2=x j^2+(if j=i then 2*t*x j+t^2 else 0):=by
  by_cases h:j=i <;>simp [h] <;>ring
 simp_rw [E,sum_add_distrib]
 simp <;>ring
theorem radSq_jet(x:Space)(i:Fin 3):
 HasDerivAt (fun t:ℝ=>radSq (x+t•axis i)) (2*x i) 0:=by
 simp only [radSq_line]
 have H:=((hasDerivAt_const (0:ℝ) (radSq x)).add (((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const (x i))).add
   ((hasDerivAt_id (0:ℝ)).pow 2)
 simpa [Pi.add_def,Pi.pow_def] using H
theorem radius_jet{x:Space}(hx:x≠0)(i:Fin 3):
 HasDerivAt (fun t:ℝ=>radius (x+t•axis i)) (x i/radius x) 0:=by
 have E:0<radSq x:=by unfold radSq;rw [←EuclideanSpace.real_norm_sq_eq];exact sq_pos_of_pos (norm_pos_iff.mpr hx)
 have H:= (radSq_jet x i).sqrt (by simpa using E.ne')
 apply H.congr_deriv
 simp only [zero_smul,add_zero]
 unfold radius
 ring
def wave(a:ℝ)(x:Space):ℝ:=exp (-a*radius x)
def part(f:Space→ℝ)(i:Fin 3)(x:Space):ℝ:=deriv (fun t:ℝ=>f (x+t•axis i)) 0
theorem wave_partial(a:ℝ){x:Space}(hx:x≠0)(i:Fin 3):
 part (wave a) i x=(-a*x i/radius x)*wave a x:=by
 have E:=((radius_jet hx i).const_mul (-a)).exp
 change deriv (fun t:ℝ=>exp (-a*radius (x+t•axis i))) 0=_
 rw [E.deriv]
 simp only [zero_smul,add_zero,wave]
 ring
theorem wave_second(a:ℝ){x:Space}(hx:x≠0)(i:Fin 3):
 part (part (wave a) i) i x=
   (a^2*x i^2/(radius x)^2-a/radius x+a*x i^2/(radius x)^3)*wave a x:=by
 have R:=radius_jet hx i
 have U:HasDerivAt (fun t:ℝ=>(x+t•axis i) i) 1 0:=by
  have E:(fun t:ℝ=>(x+t•axis i) i)=fun t=>x i+t:=by
   funext t
   change x i+t*(if i=i then 1 else 0)=_
   simp
  rw [E]
  exact (hasDerivAt_id (0:ℝ)).const_add _
 have D:=((U.const_mul (-a)).div R (by simpa using (radius_pos hx).ne')).mul ((R.const_mul (-a)).exp)
 have C:ContinuousAt (fun t:ℝ=>x+t•axis i) 0:=by fun_prop
 have N:∀ᶠ t in 𝓝 (0:ℝ),x+t•axis i≠0:=C.eventually_ne (by simpa using hx)
 have E:(fun t:ℝ=>part (wave a) i (x+t•axis i))=ᶠ[𝓝 (0:ℝ)]
   (fun t:ℝ=>(-a*(x+t•axis i) i/radius (x+t•axis i))*wave a (x+t•axis i)):=N.mono fun t ht=>wave_partial a ht i
 change deriv (fun t:ℝ=>part (wave a) i (x+t•axis i)) 0=_
 rw [E.deriv_eq]
 unfold wave
 have J:=D.deriv
 change deriv (fun t:ℝ=>(-a*(x+t•axis i) i/radius (x+t•axis i))*exp (-a*radius (x+t•axis i))) 0=_ at J
 rw [J]
 simp only [zero_smul,add_zero,mul_one,one_mul,pow_succ,Pi.div_apply]
 field_simp [(radius_pos hx).ne']
 <;>ring
 <;>simp
def laplacian(f:Space→ℝ)(x:Space):ℝ:=∑i:Fin 3,part (part f i) i x
theorem actual_wave_laplacian(a:ℝ){x:Space}(hx:x≠0):
 laplacian (wave a) x=(a^2-2*a/radius x)*wave a x:=by
 unfold laplacian
 simp_rw [wave_second a hx]
 simp only [←sum_mul,sum_add_distrib,sum_sub_distrib,←sum_div,←mul_sum]
 have E:(∑i:Fin 3,x i^2)=(radius x)^2:=by
  unfold radius radSq
  rw [sq_sqrt (sum_nonneg fun _ _=>sq_nonneg _)]
 rw [E]
 simp [nsmul_eq_mul]
 field_simp [(radius_pos hx).ne']
 <;>ring
 <;>simp
def spatialHamiltonian(μ κ:ℝ)(f:Space→ℝ)(x:Space):ℝ:=
 -laplacian f x/(2*μ)-κ/radius x*f x
theorem actual_cartesian_ground{μ κ:ℝ}(mp:0<μ){x:Space}(hx:x≠0):
 spatialHamiltonian μ κ (wave (μ*κ)) x=(-μ*κ^2/2)*wave (μ*κ) x:=by
 unfold spatialHamiltonian
 rw [actual_wave_laplacian _ hx]
 field_simp [mp.ne',(radius_pos hx).ne']
 <;>ring
#print axioms actual_wave_laplacian
#print axioms actual_cartesian_ground
end AdS5CFT4.Moduli.CoulombOnium
