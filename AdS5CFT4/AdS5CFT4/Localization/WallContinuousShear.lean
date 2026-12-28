import AdS5CFT4.Localization.WallRadialAllPhases
/-! Continuous T shear on the actual finite-rank localized Dirichlet
hemisphere waves. The physical operation is the Gaussian level-one
boundary phase in this fixed Cartan/contact-term convention.
The quiver S integral ignores internal collisions because of the
genuine vanishing Weyl weight, so composition can be proved on
regular external Cartan points without evaluating singular ratios. -/
noncomputable section
open Complex Real MeasureTheory
namespace AdS5CFT4.Localization.WallRadial
open WallCartan WallHemisphere WallObservable WallGaussianPair WallHyper WallRootLimit

def phaseT{n:ℕ}(x:C n):ℂ:=Complex.exp ((π:ℂ)*I*((‖x‖^2:ℝ):ℂ))
def T{n:ℕ}(f:C n→ℂ)(x:C n):ℂ:=phaseT x*f x
def ST{n:ℕ}(f:C n→ℂ):C n→ℂ:=S (T f)

theorem packet_shear{n:ℕ}(k:ℕ)(s:ℂ)(x:C n):
    T (protectedHemisphere k s) x=protectedHemisphere k (s-I) x:=by
  have A:width (s-I)=width s:=by simp [width]
  unfold T phaseT protectedHemisphere classFn protectedPacket packet W
  rw [A,←mul_div_assoc]
  have E:Complex.exp ((π:ℂ)*I*((‖x‖^2:ℝ):ℂ))*
      ((LP n k).eval (width s*(qrad x:ℂ))*
        (Complex.exp (-(π:ℂ)*s*((‖x‖^2:ℝ):ℂ))*poly x))=
      (LP n k).eval (width s*(qrad x:ℂ))*
        (Complex.exp (-(π:ℂ)*(s-I)*((‖x‖^2:ℝ):ℂ))*poly x):=by
    rw [show -(π:ℂ)*(s-I)*((‖x‖^2:ℝ):ℂ)=
      (π:ℂ)*I*((‖x‖^2:ℝ):ℂ)+(-(π:ℂ)*s*((‖x‖^2:ℝ):ℂ)) by ring,Complex.exp_add]
    ring
  -- the source factor is exactly the same exponential, including at collision
  rw [E]

theorem S_regular_congr{n:ℕ}{f g:C n→ℂ}
    (H:∀x,Function.Injective (coord x)→f x=g x)(m:C n):
    S f m=S g m:=by
  unfold S
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  by_cases X:Function.Injective (coord x)
  · rw [H x X]
  · have D:rad x=0:=by unfold rad;exact_mod_cast Δ_zero X
    simp [D]

theorem ST_regular_congr{n:ℕ}{f g:C n→ℂ}
    (H:∀x,Function.Injective (coord x)→f x=g x)(m:C n):
    ST f m=ST g m:=by
  apply S_regular_congr _ m
  intro x X
  rw [T,T,H x X]

theorem ST_linear{n:ℕ}(a:ℂ)(f:C n→ℂ)(m:C n):
    ST (fun x=>a*f x) m=a*ST f m:=by
  unfold ST S T
  have E(x:C n):WallQuiver.Z n (coord m) (coord x)*rad x^2*(phaseT x*(a*f x))=
      a*(WallQuiver.Z n (coord m) (coord x)*rad x^2*(phaseT x*f x)):=by ring
  simp_rw [E,integral_const_mul,mul_div_assoc]

theorem ST_power_packet{n:ℕ}{f:C n→ℂ}{a:ℂ}
    (H:∀m,Function.Injective (coord m)→ST f m=a*f m)(j:ℕ)(m:C n)
    (M:Function.Injective (coord m)):
    (ST^[j]) f m=a^j*f m:=by
  induction j generalizing m with
  | zero=>simp
  | succ j IH=>
    rw [Function.iterate_succ_apply']
    rw [ST_regular_congr IH m,ST_linear,H m M,pow_succ]
    ring

#print axioms packet_shear
#print axioms ST_power_packet
end AdS5CFT4.Localization.WallRadial
