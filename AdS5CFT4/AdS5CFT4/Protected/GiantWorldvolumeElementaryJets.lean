import AdS5CFT4.Protected.GiantWorldvolumeJetOps

/-! Elementary actual second-order coefficients for perturbing the
round-sphere polar angle and the scaled Cartesian AdS transverse
coordinates. The AdS radial-metric correction starts at perturbation
order four, including its genuine smooth rational denominator. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantFluct
open Real

theorem jet_eps2(v:ℝ):Jet (fun t:ℝ=>t^2*v) ⟨0,0,v⟩:=by
 have E:=jet_mul (jet_mul jet_id jet_id) (jet_const v)
 convert E using 1
 · funext t;ring
 · simp [jmul,jconst]

theorem jet_eps4(v:ℝ):Jet (fun t:ℝ=>t^4*v) ⟨0,0,0⟩:=by
 have E:=jet_mul (jet_eps2 1) (jet_eps2 v)
 convert E using 1
 · funext t;ring
 · simp [jmul]

theorem jet_den_inverse(v:ℝ):Jet (fun t:ℝ=>(1+t^2*v)⁻¹) ⟨1,0,-v⟩:=by
 have E:=jet_inv (jet_add (jet_const 1) (jet_eps2 v)) (by simp [jadd,jconst])
 simpa [jinv,jadd,jconst] using E

theorem jet_radial_tail(v w:ℝ):Jet (fun t:ℝ=>t^4*v/(1+t^2*w)) ⟨0,0,0⟩:=by
 have E:=jet_mul (jet_eps4 v) (jet_den_inverse w)
 convert E using 1
 · funext t;rw [div_eq_mul_inv]
 · simp [jmul]

theorem jet_sin_sq(x v:ℝ):Jet (fun t=>sin (x+t*v)^2) ⟨sin x^2,2*sin x*cos x*v,(cos x^2-sin x^2)*v^2⟩:=by
 have E:=jet_mul (jet_sin_affine x v) (jet_sin_affine x v)
 convert E using 1
 · funext t;ring
 · unfold jmul
   congr 1 <;>ring

theorem jet_cos_sq(x v:ℝ):Jet (fun t=>cos (x+t*v)^2) ⟨cos x^2,-2*sin x*cos x*v,(sin x^2-cos x^2)*v^2⟩:=by
 have E:=jet_mul (jet_cos_affine x v) (jet_cos_affine x v)
 convert E using 1
 · funext t;ring
 · unfold jmul
   congr 1 <;>ring

theorem jet_sin_four(x v:ℝ):Jet (fun t=>sin (x+t*v)^4) ⟨sin x^4,4*sin x^3*cos x*v,(6*sin x^2*cos x^2-2*sin x^4)*v^2⟩:=by
 have E:=jet_mul (jet_sin_sq x v) (jet_sin_sq x v)
 convert E using 1
 · funext t;ring
 · unfold jmul
   congr 1 <;>ring

#print axioms jet_radial_tail
#print axioms jet_sin_four
end AdS5CFT4.Protected.GiantFluct
