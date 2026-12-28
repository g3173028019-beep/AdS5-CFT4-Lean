import AdS5CFT4.Perturbative.HexagonPhysicalMeasure
import AdS5CFT4.Perturbative.MagnonStringExterior

/-! Actual reflected rapidities and rank-one physical-sheet
Watson reversal. This is the SL(2) scalar factor, not a result
for the unrestricted matrix S-matrix. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Hexagon
open Complex QSC.SmallSpin
open scoped ComplexConjugate

theorem xp_reflect (g u : ℝ) (G : 0<g) : xp g (-u)= -xm g u := by
  apply MagnonString.right_unique g _ _ G (xp_spec g (-u) G).1
    (by simpa using (xm_spec g u G).1)
  rw [(xp_spec g (-u) G).2]
  unfold uniformU
  rw [inv_neg,show -xm g u+- (xm g u)⁻¹= -(xm g u+(xm g u)⁻¹) by ring,mul_neg]
  change ((-u:ℝ):ℂ)+I/2= -uniformU g (xm g u)
  rw [(xm_spec g u G).2]
  push_cast
  ring

theorem xm_reflect (g u : ℝ) (G : 0<g) : xm g (-u)= -xp g u := by
  unfold xm at *
  rw [xp_reflect g u G]
  simp [xm]

def marker (g u : ℝ) := xp g u/xm g u

theorem marker_norm (g u : ℝ) (G : 0<g) : ‖marker g u‖=1 := by
  unfold marker
  rw [norm_div,show ‖xm g u‖=‖xp g u‖ by simp [xm]]
  exact div_self (norm_ne_zero_iff.mpr (xp_ne g u G))

theorem marker_reflect (g u : ℝ) (G : 0<g) :
    marker g (-u)=conj (marker g u) := by
  unfold marker
  rw [xp_reflect g u G,xm_reflect g u G,neg_div_neg_eq]
  simp [xm,map_div₀]

theorem marker_cyclic (g u : ℝ) (G : 0<g) : marker g u*marker g (-u)=1 := by
  rw [marker_reflect g u G,Complex.mul_conj',marker_norm g u G]
  norm_num

theorem Zconj (g u v : ℝ) :
    conj (Z (xm g u) (xp g v))=Z (xm g v) (xp g u) := by
  simp [Z,xm,map_sub,map_mul,map_inv₀,mul_comm]

theorem Rconj (g u v : ℝ) :
    conj (R g u v)=R g v u := by
  unfold R
  rw [map_mul,map_div₀,map_mul,map_pow,Zconj,←sigma_conj_exchange]
  simp [Z,xm,map_sub,map_mul,map_inv₀,mul_comm]

theorem h_reversal (g u v : ℝ) (G : 0<g) :
    h g v u=conj (h g u v) := by
  rw [h_regular g u v G,h_regular g v u G]
  rw [map_div₀,map_div₀,Rconj]
  simp only [map_sub,Complex.conj_ofReal,Complex.conj_I,sub_neg_eq_add]
  rw [show ((v-u:ℝ):ℂ)= -((u-v:ℝ):ℂ) by push_cast;ring,
    show -((u-v:ℝ):ℂ)-I= -(((u-v:ℝ):ℂ)+I) by ring,neg_div_neg_eq]

theorem h_ne (g u v : ℝ) (G : 0<g) (N : u≠v) : h g u v≠0 := by
  rw [h_regular g u v G]
  have D:((u-v:ℝ):ℂ)-I≠0:=by intro H;have E:=congrArg Complex.im H;simp [Complex.sub_im] at E
  exact div_ne_zero (div_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr N)) D) (Rne g u v G)

def scatter (g u v : ℝ) := h g u v/h g v u

theorem scatter_unitary (g u v : ℝ) (G : 0<g) (N : u≠v) :
    ‖scatter g u v‖=1 := by
  unfold scatter
  rw [h_reversal g u v G,norm_div,Complex.norm_conj,div_self (norm_ne_zero_iff.mpr (h_ne g u v G N))]

#print axioms marker_cyclic
#print axioms h_reversal
#print axioms scatter_unitary
end AdS5CFT4.Perturbative.Hexagon
