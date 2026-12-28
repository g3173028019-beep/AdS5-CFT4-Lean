import AdS5CFT4.Localization.SurfaceBendingMomenta
/-! Actual divergence of radial and azimuthal gradient momenta. The
mixed-partial terms cancel for smooth fields; the remaining orientation
term is -4J ∂φU/z², rather than a free diagonal mass assumption. -/
noncomputable section
open Real Matrix
namespace AdS5CFT4.Localization.SurfaceBending
theorem radial_momentum_deriv {κ z:ℝ}(Z:0<z){f g:ℝ→ℝ}{df dg:ℝ}
    (F:HasDerivAt f df z)(G:HasDerivAt g dg z):
    HasDerivAt (fun t↦(f t+g t/t)/(c κ*t^3))
      ((df+dg/z-3*f z/z-4*g z/z^2)/(c κ*z^3)) z:=by
  have C:0<c κ:=by unfold c;positivity
  have H:=hasDerivAt_id z
  have D:HasDerivAt (fun t:ℝ↦c κ*t^3) (3*c κ*z^2) z:=by
    convert (H.pow 3).const_mul (c κ) using 1 <;>norm_num [Pi.pow_apply,id_eq] <;>ring
  convert (F.fun_add (G.fun_div H Z.ne')).fun_div D (by positivity : c κ*z^3≠0) using 1
  simp [Pi.pow_apply,id_eq]
  field_simp [Z.ne',C.ne'] <;>simp only [id_eq] <;>ring
theorem angle_momentum_deriv (κ:ℝ){z:ℝ}(Z:0<z){f g:ℝ→ℝ}{df dg t:ℝ}
    (F:HasDerivAt f df t)(G:HasDerivAt g dg t):
    HasDerivAt (fun θ↦(f θ/z^2-g θ/z)/(c κ*z^3))
      ((df/z^2-dg/z)/(c κ*z^3)) t:=
  ((F.div_const _).fun_sub (G.div_const _)).div_const _
theorem parallel_momentum_deriv (z:ℝ){f:ℝ→ℝ}{df t:ℝ}(F:HasDerivAt f df t):
    HasDerivAt (fun x↦f x/z^3) (df/z^3) t:=F.div_const _
theorem momentum_z(κ z:ℝ)(p:Matrix (Fin 2) (Fin 4) ℝ)(a:Fin 2):
    momentum κ z p 2 a=(p a 2+rotate90 (column p 3) a/z)/(c κ*z^3):=by simp [momentum]
theorem momentum_phi(κ z:ℝ)(p:Matrix (Fin 2) (Fin 4) ℝ)(a:Fin 2):
    momentum κ z p 3 a=(p a 3/z^2-rotate90 (column p 2) a/z)/(c κ*z^3):=by simp [momentum]
theorem momenta_divergence(κ:ℝ){z θ:ℝ}(Z:0<z)
    {uz rotPhi uphi rotZ u0 u1:ℝ→ℝ}
    {uzz mixed uphiphi d0 d1:ℝ}
    (Z1:HasDerivAt uz uzz z)(Z2:HasDerivAt rotPhi mixed z)
    (P1:HasDerivAt uphi uphiphi θ)(P2:HasDerivAt rotZ mixed θ)
    (F0:HasDerivAt u0 d0 0)(F1:HasDerivAt u1 d1 0):
    (deriv (fun t↦(uz t+rotPhi t/t)/(c κ*t^3)) z+
     deriv (fun t↦(uphi t/z^2-rotZ t/z)/(c κ*z^3)) θ+
     deriv (fun t↦u0 t/z^3) 0+deriv (fun t↦u1 t/z^3) 0)*(c κ*z^3)=
    uzz-3*uz z/z+(uphiphi-4*rotPhi z)/z^2+c κ*(d0+d1):=by
  rw [(radial_momentum_deriv Z Z1 Z2).deriv,(angle_momentum_deriv κ Z P1 P2).deriv,
    (parallel_momentum_deriv z F0).deriv,(parallel_momentum_deriv z F1).deriv]
  have C:0<c κ:=by unfold c;positivity
  field_simp [Z.ne',C.ne'] <;>ring
#print axioms radial_momentum_deriv
#print axioms momenta_divergence
end AdS5CFT4.Localization.SurfaceBending
