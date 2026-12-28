import AdS5CFT4.Perturbative.NarainLatticePoisson
import AdS5CFT4.Perturbative.TorusGSOModularDensity

/-! S and T on the actual winding-saddle lattice. The shear
shift and modular inverse reindex winding numbers by explicit
integer bijections. No modular invariance assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Narain
open Complex

def Tlabels : (ℤ×ℤ)≃(ℤ×ℤ) where
  toFun z:=(z.1,z.2-z.1)
  invFun z:=(z.1,z.2+z.1)
  left_inv z:=by rcases z with ⟨m,n⟩;simp
  right_inv z:=by rcases z with ⟨m,n⟩;simp

def Slabels : (ℤ×ℤ)≃(ℤ×ℤ) where
  toFun z:=(z.2,-z.1)
  invFun z:=(-z.2,z.1)
  left_inv z:=by rcases z with ⟨m,n⟩;simp
  right_inv z:=by rcases z with ⟨m,n⟩;simp

theorem windingQuadratic_T(x y:ℝ)(z:ℤ×ℤ):
    windingQuadratic (x+1) y z.1 z.2=windingQuadratic x y (Tlabels z).1 (Tlabels z).2:=by
  unfold windingQuadratic Tlabels
  dsimp
  push_cast
  ring

theorem windWeight_T(k:ℝ)(τ:ℂ)(z:ℤ×ℤ):
    windWeight k (τ+1).re (τ+1).im z=windWeight k τ.re τ.im (Tlabels z):=by
  simp only [add_re,one_re,add_im,one_im,add_zero,windWeight,windingQuadratic_T]

theorem windZ_T(k:ℝ)(τ:ℂ):
    windZ k (τ+1).re (τ+1).im=windZ k τ.re τ.im:=by
  unfold windZ
  simp only [add_im,one_im,add_zero]
  have E: (∑' z:ℤ×ℤ,windWeight k (τ+1).re τ.im z)=∑' z:ℤ×ℤ,windWeight k τ.re τ.im z:=by
    rw [←Tlabels.tsum_eq (windWeight k τ.re τ.im)]
    apply tsum_congr
    intro z
    simpa using windWeight_T k τ z
  rw [E]

theorem normSq_pos_upper {τ:ℂ}(h:0<τ.im):0<normSq τ:=
  normSq_pos.mpr (GSO.upper_ne_zero h)

theorem Sarg_re(τ:ℂ):(GSO.Sarg τ).re= -τ.re/normSq τ:=by
  unfold GSO.Sarg
  rw [neg_div,one_div,neg_re,inv_re]
  ring

theorem Sarg_im_sq(τ:ℂ):(GSO.Sarg τ).im=τ.im/normSq τ:=by
  rw [GSO.im_Sarg,normSq_eq_norm_sq]

theorem winding_action_S(x y:ℝ)(hy:0<y)(m n:ℤ):
    windingQuadratic (-x/(x^2+y^2)) (y/(x^2+y^2)) m n/(y/(x^2+y^2))=
      windingQuadratic x y n (-m)/y:=by
  unfold windingQuadratic
  push_cast
  have hd:0<x^2+y^2:=by positivity
  field_simp [hy.ne',hd.ne']
  ring

theorem windWeight_S(k:ℝ){τ:ℂ}(h:0<τ.im)(z:ℤ×ℤ):
    windWeight k (GSO.Sarg τ).re (GSO.Sarg τ).im z=windWeight k τ.re τ.im (Slabels z):=by
  have H:=winding_action_S τ.re τ.im h z.1 z.2
  rw [Sarg_re,Sarg_im_sq,normSq_apply]
  simp only [←pow_two]
  unfold windWeight
  rw [show (-(Real.pi:ℂ)*(k/(τ.im/(τ.re^2+τ.im^2)):ℝ)*
        (windingQuadratic (-τ.re/(τ.re^2+τ.im^2)) (τ.im/(τ.re^2+τ.im^2)) z.1 z.2:ℝ))=
      -(Real.pi:ℂ)*(k:ℂ)*
        ((windingQuadratic (-τ.re/(τ.re^2+τ.im^2)) (τ.im/(τ.re^2+τ.im^2)) z.1 z.2/(τ.im/(τ.re^2+τ.im^2)):ℝ):ℂ) by push_cast;ring]
  rw [H]
  unfold Slabels
  dsimp
  push_cast
  congr 1
  ring

theorem sqrt_prefactor_S {k:ℝ}(hk:0<k){τ:ℂ}(h:0<τ.im):
    Real.sqrt (k/(GSO.Sarg τ).im)=Real.sqrt (k/τ.im)*‖τ‖:=by
  rw [GSO.im_Sarg]
  have N:‖τ‖≠0:=norm_ne_zero_iff.mpr (GSO.upper_ne_zero h)
  rw [show k/(τ.im/‖τ‖^2)=k/τ.im*‖τ‖^2 by field_simp [h.ne',N] <;>ring,
    Real.sqrt_mul (div_nonneg hk.le h.le),Real.sqrt_sq (norm_nonneg _)]

theorem windZ_S {k:ℝ}(hk:0<k){τ:ℂ}(h:0<τ.im):
    windZ k (GSO.Sarg τ).re (GSO.Sarg τ).im=(‖τ‖:ℂ)*windZ k τ.re τ.im:=by
  unfold windZ
  rw [sqrt_prefactor_S hk h,Complex.ofReal_mul]
  have E: (∑' z:ℤ×ℤ,windWeight k (GSO.Sarg τ).re (GSO.Sarg τ).im z)=
      ∑' z:ℤ×ℤ,windWeight k τ.re τ.im z:=by
    rw [←Slabels.tsum_eq (windWeight k τ.re τ.im)]
    exact tsum_congr (windWeight_S k h)
  rw [E]
  ring

#print axioms windZ_T
#print axioms windZ_S
end AdS5CFT4.Perturbative.Narain
