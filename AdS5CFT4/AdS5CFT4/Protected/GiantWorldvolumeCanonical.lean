import AdS5CFT4.Protected.GiantWorldvolumeQuadraticDBI

/-! Canonical local field normalization for an interior sphere giant.
The original DBI-derived density has a positive unit kinetic form
on all six active transverse fields; the mixed gyroterm becomes
2 u v̇. The exact physical normalization is u=sinθ χ, v=cosθ ψ,
z_A=sinθ Y_A. The angular coordinate ψ is cyclic, so only dψ is
needed in this local density. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantFluct
open Real Finset
open scoped Classical

def normalizeMode(s c:ℝ)(k:LocalMode):LocalMode:=⟨s*k.chi,fun i=>s*k.dchi i,fun i=>c*k.dpsi i,
 fun a=>s*k.Y a,fun i a=>s*k.dY i a⟩

def canonicalDensity(k:LocalMode):ℝ:=
 (spatialTimeKin k-spatialGradientKin k-dot k.Y k.Y+k.dpsi 0^2-azimuthGradient k)/2+2*k.chi*k.dpsi 0

theorem actual_canonical_normalization(θ:ℝ)(k:LocalMode):
 quadraticDensity θ k=canonicalDensity (normalizeMode (sin θ) (cos θ) k):=by
 unfold quadraticDensity canonicalDensity spatialTimeKin spatialGradientKin azimuthGradient normalizeMode
 simp only [dot_scaled_left,dot_scaled_right]
 simp_rw [Fin.sum_univ_succ]
 ring

def perturb(k v:LocalMode)(t:ℝ):LocalMode:=⟨k.chi+t*v.chi,fun i=>k.dchi i+t*v.dchi i,
 fun i=>k.dpsi i+t*v.dpsi i,fun a=>k.Y a+t*v.Y a,fun i a=>k.dY i a+t*v.dY i a⟩

lemma actual_dot_comm(u v:Four):dot u v=dot v u:=by
 unfold dot;apply sum_congr rfl;intro i hi;ring

theorem actual_dot_direction(u v a b:Four):HasDerivAt (fun t:ℝ=>dot (fun i=>u i+t*a i) (fun i=>v i+t*b i))
 (dot a v+dot u b) 0:=by
 have D(i:Fin 4):HasDerivAt (fun t:ℝ=>(u i+t*a i)*(v i+t*b i)) (a i*(v i)+u i*(b i)) 0:=(jet_mul (jet_affine (u i) (a i)) (jet_affine (v i) (b i))).first
 unfold dot
 rw [←sum_add_distrib]
 exact HasDerivAt.fun_sum (fun i _=>D i)

lemma affine_square_deriv(x v:ℝ):HasDerivAt (fun t:ℝ=>(x+t*v)^2) (2*x*v) 0:=by
 have H:=(jet_affine x v).first.pow 2
 apply H.congr_deriv
 simp <;>ring

theorem actual_canonical_variation(k v:LocalMode):HasDerivAt (fun t=>canonicalDensity (perturb k v t))
 (dot (k.dY 0) (v.dY 0)+k.dchi 0*v.dchi 0+k.dpsi 0*v.dpsi 0-
 (∑i:Fin 3,(dot (k.dY i.succ) (v.dY i.succ)+k.dchi i.succ*v.dchi i.succ+k.dpsi i.succ*v.dpsi i.succ))-
 dot k.Y v.Y+2*v.chi*k.dpsi 0+2*k.chi*v.dpsi 0) 0:=by
 have A:HasDerivAt (fun t=>spatialTimeKin (perturb k v t))
  (2*dot (k.dY 0) (v.dY 0)+2*k.dchi 0*v.dchi 0) 0:=by
  have E:=(actual_dot_direction (k.dY 0) (k.dY 0) (v.dY 0) (v.dY 0)).add (affine_square_deriv (k.dchi 0) (v.dchi 0))
  apply E.congr_deriv
  rw [actual_dot_comm (v.dY 0) (k.dY 0)]
  ring
 have B:HasDerivAt (fun t=>spatialGradientKin (perturb k v t))
  (∑i:Fin 3,(2*dot (k.dY i.succ) (v.dY i.succ)+2*k.dchi i.succ*v.dchi i.succ)) 0:=by
  apply HasDerivAt.fun_sum
  intro i hi
  have E:=(actual_dot_direction (k.dY i.succ) (k.dY i.succ) (v.dY i.succ) (v.dY i.succ)).add (affine_square_deriv (k.dchi i.succ) (v.dchi i.succ))
  apply E.congr_deriv
  rw [actual_dot_comm (v.dY i.succ) (k.dY i.succ)]
  ring
 have C:HasDerivAt (fun t=>dot (perturb k v t).Y (perturb k v t).Y) (2*dot k.Y v.Y) 0:=by
  apply (actual_dot_direction k.Y k.Y v.Y v.Y).congr_deriv
  rw [actual_dot_comm v.Y k.Y]
  ring
 have D:=affine_square_deriv (k.dpsi 0) (v.dpsi 0)
 have E:HasDerivAt (fun t=>azimuthGradient (perturb k v t)) (∑i:Fin 3,2*k.dpsi i.succ*v.dpsi i.succ) 0:=
  HasDerivAt.fun_sum (fun i _=>affine_square_deriv (k.dpsi i.succ) (v.dpsi i.succ))
 have F:HasDerivAt (fun t=>2*(perturb k v t).chi*(perturb k v t).dpsi 0) (2*v.chi*k.dpsi 0+2*k.chi*v.dpsi 0) 0:=by
  have H:=(jet_mul (jet_mul (jet_const 2) (jet_affine k.chi v.chi)) (jet_affine (k.dpsi 0) (v.dpsi 0))).first
  simpa [jmul,jconst,perturb] using H
 have H:=((((A.sub B).sub C).add D).sub E).div_const 2
 have Q:=H.add F
 apply Q.congr_deriv
 have B0:(∑i:Fin 3,(2*dot (k.dY i.succ) (v.dY i.succ)+2*k.dchi i.succ*v.dchi i.succ))=2*(∑i:Fin 3,(dot (k.dY i.succ) (v.dY i.succ)+k.dchi i.succ*v.dchi i.succ)):=by
  rw [mul_sum];apply sum_congr rfl;intro i hi;ring
 have E0:(∑i:Fin 3,2*k.dpsi i.succ*v.dpsi i.succ)=2*(∑i:Fin 3,k.dpsi i.succ*v.dpsi i.succ):=by
  rw [mul_sum];apply sum_congr rfl;intro i hi;ring
 rw [B0,E0]
 simp only [sum_add_distrib]
 ring

#print axioms actual_canonical_normalization
#print axioms actual_canonical_variation
end AdS5CFT4.Protected.GiantFluct
