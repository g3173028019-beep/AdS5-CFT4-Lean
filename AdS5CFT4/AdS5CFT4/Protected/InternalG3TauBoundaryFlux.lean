import AdS5CFT4.Protected.InternalG3TauPhysicalVertex
/-! Actual Poincare radial current and a normalizable UV test
class. The light/heavy internal two-form scalar dimensions are
k+2 and k+6 (k≥1), τ has Δ=4. With the corresponding bounded
field and first radial derivative falloffs, the selected cubic
boundary flux tends to zero as z→0. This does not discard a
non-normalizable Witten source, temporal edges or an IR boundary. -/
noncomputable section
namespace AdS5CFT4.Protected.InternalG3Tau
open Filter Set Complex Real
open scoped Topology

def radialBoundary(L z:ℝ)(t f g dt df dg:ℂ):ℂ:=
 ((L/z:ℝ):ℂ)^3*(t*(df*g+f*dg)-f*g*dt)

theorem actual_radial_read(L:ℝ)(x:Coord)(t f g:Scalar)
 (hf:Differentiable ℝ f)(hg:Differentiable ℝ g):
 mixedCurrent (weights L) t f g 4 x=
 radialBoundary L (x 4) (t x) (f x) (g x)
   (pd t x 4) (pd f x 4) (pd g x 4):=by
 unfold mixedCurrent radialBoundary
 rw [flux_product (weights L) f g 4 hf hg]
 unfold flux weights warp eps
 norm_num
 ring

theorem true_UV_bound(L z Kt Kf Kg:ℝ)(k:ℕ)(hL:0<L)(hz:0<z)
 (ht:0≤Kt)(hf:0≤Kf)(hg:0≤Kg)
 (t f g dt df dg:ℂ)
 (T:‖t‖≤Kt*z^4)(T':‖dt‖≤Kt*z^3)
 (F:‖f‖≤Kf*z^(k+6))(F':‖df‖≤Kf*z^(k+5))
 (G:‖g‖≤Kg*z^(k+2))(G':‖dg‖≤Kg*z^(k+1)):
 ‖radialBoundary L z t f g dt df dg‖≤3*L^3*Kt*Kf*Kg*z^(2*k+8):=by
 have A:‖df*g‖≤(Kf*z^(k+5))*(Kg*z^(k+2)):=by
   rw [norm_mul]
   exact mul_le_mul F' G (norm_nonneg _) (by positivity)
 have B:‖f*dg‖≤(Kf*z^(k+6))*(Kg*z^(k+1)):=by
   rw [norm_mul]
   exact mul_le_mul F G' (norm_nonneg _) (by positivity)
 have C:‖f*g*dt‖≤((Kf*z^(k+6))*(Kg*z^(k+2)))*(Kt*z^3):=by
   simp only [norm_mul]
   exact mul_le_mul (mul_le_mul F G (norm_nonneg _) (by positivity)) T' (norm_nonneg _) (by positivity)
 have D:‖t*(df*g+f*dg)‖≤(Kt*z^4)*
     ((Kf*z^(k+5))*(Kg*z^(k+2))+(Kf*z^(k+6))*(Kg*z^(k+1))) :=by
   rw [norm_mul]
   exact mul_le_mul T ((norm_add_le _ _).trans (add_le_add A B)) (norm_nonneg _) (by positivity)
 unfold radialBoundary
 rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos hL hz)]
 calc
   _≤(L/z)^3*((Kt*z^4)*
     ((Kf*z^(k+5))*(Kg*z^(k+2))+(Kf*z^(k+6))*(Kg*z^(k+1)))+
     ((Kf*z^(k+6))*(Kg*z^(k+2)))*(Kt*z^3)):=
     mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add D C)) (by positivity)
   _=3*L^3*Kt*Kf*Kg*z^(2*k+8):=by
     rw [pow_add z (2*k) 8,Nat.mul_comm 2 k,pow_mul]
     simp only [pow_add,div_pow]
     field_simp [hz.ne'] <;>ring

theorem normalizable_radial_boundary_vanish(L Kt Kf Kg:ℝ)(k:ℕ)
 (hL:0<L)(ht:0≤Kt)(hf:0≤Kf)(hg:0≤Kg)
 (t f g dt df dg:ℝ→ℂ)
 (falloff:∀ᶠ z in 𝓝[>] (0:ℝ),
   ‖t z‖≤Kt*z^4 ∧ ‖dt z‖≤Kt*z^3 ∧
   ‖f z‖≤Kf*z^(k+6) ∧ ‖df z‖≤Kf*z^(k+5) ∧
   ‖g z‖≤Kg*z^(k+2) ∧ ‖dg z‖≤Kg*z^(k+1)):
 Tendsto (fun z=>radialBoundary L z (t z) (f z) (g z) (dt z) (df z) (dg z))
 (𝓝[>] (0:ℝ)) (𝓝 0):=by
 have C:Continuous (fun z:ℝ=>3*L^3*Kt*Kf*Kg*z^(2*k+8)):=by fun_prop
 have H:Tendsto (fun z:ℝ=>3*L^3*Kt*Kf*Kg*z^(2*k+8)) (𝓝[>] 0) (𝓝 0):=by
   have E:3*L^3*Kt*Kf*Kg*(0:ℝ)^(2*k+8)=0:=by rw [zero_pow (by omega),mul_zero]
   simpa only [E] using (C.continuousAt (x:=0).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
 apply squeeze_zero_norm' _ H
 filter_upwards [self_mem_nhdsWithin,falloff] with z Z F
 exact true_UV_bound L z Kt Kf Kg k hL Z ht hf hg _ _ _ _ _ _ F.1 F.2.1 F.2.2.1 F.2.2.2.1 F.2.2.2.2.1 F.2.2.2.2.2

#print axioms actual_radial_read
#print axioms true_UV_bound
#print axioms normalizable_radial_boundary_vanish
end AdS5CFT4.Protected.InternalG3Tau
