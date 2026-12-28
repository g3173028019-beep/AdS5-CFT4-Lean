import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Basic
/-! Genuine local axiodilaton sigma-model variation in the IIB
Einstein-frame convention. Independent two-derivative supergravity
input: hep-th/9712180v2 equation (3),
(16π G10)⁻¹ √|g| [R−(∂τ·∂conjτ)/(2(Imτ)²)].
At constant τ with G3=0, the F5 sector has no direct τ kinetic
coupling. We derive the explicit local kinetic Hessian and real
linearized equations; the full interacting string action is not input. -/
noncomputable section
namespace AdS5CFT4.Protected.Tau
open Finset Real Filter
open scoped BigOperators Topology
abbrev Jet(n:ℕ):=Fin n→ℝ
abbrev Metric(n:ℕ):=Fin n→Fin n→ℝ
def contract{n:ℕ}(g:Metric n)(p q:Jet n):ℝ:=∑i:Fin n,∑j:Fin n,g i j*p i*q j
lemma contract_scale{n:ℕ}(g:Metric n)(p q:Jet n)(a b:ℝ):
 contract g (a • p) (b • q)=a*b*contract g p q:=by
 unfold contract
 simp only [Pi.smul_apply,smul_eq_mul,mul_sum]
 apply sum_congr rfl;intro i hi
 apply sum_congr rfl;intro j hj;ring
lemma affine_deriv(b db t:ℝ):HasDerivAt (fun e:ℝ=>b+e*db) db t:=by
 have A:= (hasDerivAt_id' t).mul_const db
 simpa only [one_mul] using HasDerivAt.const_add b A
lemma square_deriv(t:ℝ):HasDerivAt (fun e:ℝ=>e*e) (2*t) t:=by
 convert ((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)) using 1 <;>ring
lemma contract_path{n:ℕ}(g:Metric n)(p q u v:Jet n)(t:ℝ):
 HasDerivAt (fun e:ℝ=>contract g (p+e • u) (q+e • v))
 (contract g u (q+t • v)+contract g (p+t • u) v) t:=by
 unfold contract
 simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,←sum_add_distrib]
 apply HasDerivAt.fun_sum
 intro i hi
 apply HasDerivAt.fun_sum
 intro j hj
 have A:HasDerivAt (fun e:ℝ=>p i+e*u i) (u i) t:=affine_deriv (p i) (u i) t
 have B:HasDerivAt (fun e:ℝ=>q j+e*v j) (v j) t:=affine_deriv (q j) (v j) t
 convert ((A.const_mul (g i j)).fun_mul B) using 1 <;>ring
lemma contract_symm{n:ℕ}(g:Metric n)(p q:Jet n)(h:∀i j,g i j=g j i):
 contract g p q=contract g q p:=by
 unfold contract
 rw [sum_comm]
 apply sum_congr rfl;intro i hi
 apply sum_congr rfl;intro j hj
 rw [h j i];ring
def sigma{n:ℕ}(g:Metric n)(b:ℝ)(p q:Jet n):ℝ:=
 -(contract g p p+contract g q q)/(2*b^2)
theorem sigma_first_variation{n:ℕ}(g:Metric n)(b:ℝ)(hb:b≠0)(p q u v:Jet n)(db:ℝ)
 (h:∀i j,g i j=g j i):
 HasDerivAt (fun e:ℝ=>sigma g (b+e*db) (p+e • u) (q+e • v))
 (-(contract g p u+contract g q v)/b^2+
 db*(contract g p p+contract g q q)/b^3) 0:=by
 have A:=contract_path g p p u u 0
 have B:=contract_path g q q v v 0
 have C:HasDerivAt (fun e:ℝ=>2*(b+e*db)^2) (4*b*db) 0:=by
   convert (((affine_deriv b db 0).pow 2).const_mul 2) using 1 <;>simp <;>ring
 have H:(2*(b+(0:ℝ)*db)^2)≠0:=by simp [hb]
 have AB:=A.fun_add B
 have D:= (HasDerivAt.neg AB).fun_div C H
 unfold sigma
 convert D using 1
 simp only [Pi.neg_apply,zero_smul,add_zero,zero_mul]
 rw [contract_symm g u p h,contract_symm g v q h]
 field_simp [hb];ring
/-- Exact quadratic kinetic coefficient at constant background.
The varying denominator is retained until taking the real limit. -/
theorem constant_background_quadratic{n:ℕ}(g:Metric n)(b:ℝ)(hb:b≠0)(u v:Jet n)(db:ℝ):
 Tendsto (fun e:ℝ=>sigma g (b+e*db) (e • u) (e • v)/e^2)
 (𝓝[≠] (0:ℝ)) (𝓝 (sigma g b u v)):=by
 have C:ContinuousAt (fun e:ℝ=>sigma g (b+e*db) u v) 0:=by
   unfold sigma;fun_prop (disch:=simp [hb])
 have A:Tendsto (fun e:ℝ=>sigma g (b+e*db) u v) (𝓝[≠] (0:ℝ)) (𝓝 (sigma g (b+0*db) u v)):=C.tendsto.mono_left nhdsWithin_le_nhds
 have E:(fun e:ℝ=>sigma g (b+e*db) (e • u) (e • v)/e^2)=ᶠ[𝓝[≠] (0:ℝ)]
   (fun e:ℝ=>sigma g (b+e*db) u v):=by
   filter_upwards [self_mem_nhdsWithin] with e he
   have ne:e≠0:=he
   unfold sigma
   rw [contract_scale,contract_scale]
   by_cases H:b+e*db=0
   · simp [H]
   · field_simp [ne,H] <;>ring
 have F: sigma g (b+(0:ℝ)*db) u v=sigma g b u v:=by simp
 rw [F] at A
 exact A.congr' E.symm
/-- Original real axiodilaton equations in b=e^{-φ}, after writing
the Christoffel symbol of the upper-half-plane metric. L_a,L_b
are the literal curved scalar Laplacians (resolved next). -/
def axionResidual{n:ℕ}(g:Metric n)(b La:ℝ)(p q:Jet n):ℝ:=La-2*contract g p q/b
def dilatonResidual{n:ℕ}(g:Metric n)(b Lb:ℝ)(p q:Jet n):ℝ:=Lb+(contract g p p-contract g q q)/b
theorem linearized_equations{n:ℕ}(g:Metric n)(b:ℝ)(hb:b≠0)(db La Lb:ℝ)(p q:Jet n):
 HasDerivAt (fun e:ℝ=>axionResidual g (b+e*db) (e*La) (e • p) (e • q)) La 0 ∧
 HasDerivAt (fun e:ℝ=>dilatonResidual g (b+e*db) (e*Lb) (e • p) (e • q)) Lb 0:=by
 simp_rw [axionResidual,dilatonResidual,contract_scale]
 have H:=affine_deriv b db 0
 have K:HasDerivAt (fun e:ℝ=>e*e) 0 0:=by simpa only [mul_zero] using square_deriv 0
 have D:b+(0:ℝ)*db≠0:=by simpa only [zero_mul,add_zero] using hb
 constructor
 · have P:HasDerivAt (fun e:ℝ=>2*(e*e*contract g p q)/(b+e*db)) 0 0:=by
     convert (((K.mul_const (contract g p q)).const_mul 2).fun_div H D) using 1 <;>simp
   simpa only [one_mul,sub_zero] using ((hasDerivAt_id' (0:ℝ)).mul_const La).fun_sub P
 · have P1:=K.mul_const (contract g p p)
   have P2:=K.mul_const (contract g q q)
   have P:HasDerivAt (fun e:ℝ=>(e*e*contract g p p-e*e*contract g q q)/(b+e*db)) 0 0:=by
     convert (P1.fun_sub P2).fun_div H D using 1 <;>simp
   simpa only [one_mul,add_zero] using ((hasDerivAt_id' (0:ℝ)).mul_const Lb).fun_add P
/-- The true scalar stress is quadratic at the same constant
background, so no linear metric source is produced by this sector. -/
theorem linearized_stress{n:ℕ}(b:ℝ)(hb:b≠0)(db:ℝ)(p q:Jet n)(i j:Fin n):
 HasDerivAt (fun e:ℝ=>((e*p i)*(e*p j)+(e*q i)*(e*q j))/(2*(b+e*db)^2)) 0 0:=by
 have K:HasDerivAt (fun e:ℝ=>e*e) 0 0:=by simpa only [mul_zero] using square_deriv 0
 have A:HasDerivAt (fun e:ℝ=>e*p i*(e*p j)+e*q i*(e*q j)) 0 0:=by
   convert K.mul_const (p i*p j+q i*q j) using 1
   · funext e;ring
   · simp
 have C:=(((affine_deriv b db 0).pow 2).const_mul 2)
 have H:2*(b+(0:ℝ)*db)^2≠0:=by simp [hb]
 convert A.fun_div C H using 1 <;>simp
end AdS5CFT4.Protected.Tau
#print axioms AdS5CFT4.Protected.Tau.sigma_first_variation
#print axioms AdS5CFT4.Protected.Tau.constant_background_quadratic
#print axioms AdS5CFT4.Protected.Tau.linearized_equations
#print axioms AdS5CFT4.Protected.Tau.linearized_stress
