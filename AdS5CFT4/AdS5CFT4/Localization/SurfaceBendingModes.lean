import AdS5CFT4.Localization.SurfaceBendingEuler
/-! Selected coupled Cartesian winding mode, at zero parallel momentum.
The normal scalar is U/y with y=sqrt(c)z; the actual indicial equation
is determined from the previously measured Hessian, not imposed as
a guessed KK spectrum. -/
noncomputable section
open Real Matrix Filter
open scoped Topology
namespace AdS5CFT4.Localization.SurfaceBending
def mode(ℓ:ℤ)(φ:ℝ):Fin 2→ℝ:=![cos ((ℓ:ℝ)*φ),sin ((ℓ:ℝ)*φ)]
theorem mode_D(ℓ:ℤ)(φ:ℝ)(a:Fin 2):
    HasDerivAt (fun t↦mode ℓ t a) ((ℓ:ℝ)*rotate90 (mode ℓ φ) a) φ:=by
  have H:HasDerivAt (fun t:ℝ↦(ℓ:ℝ)*t) (ℓ:ℝ) φ:=by simpa using (hasDerivAt_id φ).const_mul (ℓ:ℝ)
  fin_cases a
  · convert H.cos using 1 <;>simp [mode,rotate90] <;>ring
  · convert H.sin using 1 <;>simp [mode,rotate90] <;>ring
theorem mode_D2(ℓ:ℤ)(φ:ℝ)(a:Fin 2):
    HasDerivAt (fun t↦deriv (fun s↦mode ℓ s a) t) (-(ℓ:ℝ)^2*mode ℓ φ a) φ:=by
  simp_rw [(mode_D ℓ _ a).deriv]
  fin_cases a
  · convert ((mode_D ℓ φ 1).neg.const_mul (ℓ:ℝ)) using 1 <;>simp [rotate90,mode] <;>ring
  · convert ((mode_D ℓ φ 0).const_mul (ℓ:ℝ)) using 1 <;>simp [rotate90,mode] <;>ring
theorem mode_rot_D(ℓ:ℤ)(φ:ℝ)(a:Fin 2):
    rotate90 (fun b↦deriv (fun t↦mode ℓ t b) φ) a=-(ℓ:ℝ)*mode ℓ φ a:=by
  simp_rw [(mode_D ℓ φ _).deriv]
  fin_cases a <;>simp [rotate90,mode]
def profile(ℓ:ℤ)(p z φ:ℝ)(a:Fin 2):ℝ:=z^p*mode ℓ φ a
theorem profile_z(ℓ:ℤ)(p:ℝ){z:ℝ}(Z:0<z)(φ:ℝ)(a:Fin 2):
    HasDerivAt (fun t↦profile ℓ p t φ a) (p*z^(p-1)*mode ℓ φ a) z:=by
  unfold profile
  exact (Real.hasDerivAt_rpow_const (Or.inl Z.ne') : HasDerivAt (fun x:ℝ↦x^p) (p*z^(p-1)) z).mul_const (mode ℓ φ a)
theorem profile_zz(ℓ:ℤ)(p:ℝ){z:ℝ}(Z:0<z)(φ:ℝ)(a:Fin 2):
    HasDerivAt (fun t↦deriv (fun s↦profile ℓ p s φ a) t)
      (p*(p-1)*z^(p-2)*mode ℓ φ a) z:=by
  have D:HasDerivAt (fun t:ℝ↦t^(p-1)) ((p-1)*z^(p-1-1)) z:=Real.hasDerivAt_rpow_const (Or.inl Z.ne')
  have E:HasDerivAt (fun t↦p*t^(p-1)*mode ℓ φ a) (p*(p-1)*z^(p-2)*mode ℓ φ a) z:=by
    convert (D.const_mul p).mul_const (mode ℓ φ a) using 1
    rw [show p-1-1=p-2 by ring];ring
  apply E.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds Z] with t T
  exact (profile_z ℓ p T φ a).deriv
theorem profile_phi(ℓ:ℤ)(p z φ:ℝ)(a:Fin 2):
    HasDerivAt (fun t↦profile ℓ p z t a) (z^p*((ℓ:ℝ)*rotate90 (mode ℓ φ) a)) φ:=
  (mode_D ℓ φ a).const_mul (z^p)
theorem profile_phiphi(ℓ:ℤ)(p z φ:ℝ)(a:Fin 2):
    HasDerivAt (fun t↦deriv (fun s↦profile ℓ p z s a) t) (-(ℓ:ℝ)^2*profile ℓ p z φ a) φ:=by
  have E:(fun t↦deriv (fun s↦profile ℓ p z s a) t)=fun t↦z^p*deriv (fun s↦mode ℓ s a) t:=by
    funext t;rw [(profile_phi ℓ p z t a).deriv,(mode_D ℓ t a).deriv]
  rw [E]
  convert (mode_D2 ℓ φ a).const_mul (z^p) using 1 <;>unfold profile <;>ring
theorem profile_rot_phi(ℓ:ℤ)(p z φ:ℝ)(a:Fin 2):
    rotate90 (fun b↦deriv (fun t↦profile ℓ p z t b) φ) a=-(ℓ:ℝ)*profile ℓ p z φ a:=by
  simp_rw [(profile_phi ℓ p z φ _).deriv]
  fin_cases a <;> simp [rotate90,profile] <;>ring
theorem profile_equation(ℓ:ℤ)(p:ℝ){z:ℝ}(Z:0<z)(φ:ℝ)(a:Fin 2):
    deriv (fun t↦deriv (fun s↦profile ℓ p s φ a) t) z-
      3/z*deriv (fun t↦profile ℓ p t φ a) z+
      (deriv (fun t↦deriv (fun s↦profile ℓ p z s a) t) φ-
        4*rotate90 (fun b↦deriv (fun t↦profile ℓ p z t b) φ) a)/z^2=
      (p*(p-4)-(ℓ:ℝ)^2+4*ℓ)*profile ℓ p z φ a/z^2:=by
  rw [(profile_zz ℓ p Z φ a).deriv,(profile_z ℓ p Z φ a).deriv,
      (profile_phiphi ℓ p z φ a).deriv,profile_rot_phi]
  unfold profile
  rw [Real.rpow_sub Z p 2,Real.rpow_sub Z p 1]
  norm_num [Real.rpow_natCast]
  field_simp [Z.ne'] <;>ring
def upper(ℓ:ℤ):ℝ:=2+|(ℓ:ℝ)-2|
def lower(ℓ:ℤ):ℝ:=2-|(ℓ:ℝ)-2|
theorem root_factors(ℓ:ℤ)(p:ℝ):
    p*(p-4)-(ℓ:ℝ)^2+4*ℓ=(p-upper ℓ)*(p-lower ℓ):=by
  unfold upper lower
  nlinarith [sq_abs ((ℓ:ℝ)-2)]
theorem mass_root(ℓ:ℤ): (upper ℓ-1)*(upper ℓ-3)=((ℓ:ℝ)-2)^2-1:=by
  unfold upper
  nlinarith [sq_abs ((ℓ:ℝ)-2)]
#print axioms profile_equation
#print axioms mass_root
end AdS5CFT4.Localization.SurfaceBending
