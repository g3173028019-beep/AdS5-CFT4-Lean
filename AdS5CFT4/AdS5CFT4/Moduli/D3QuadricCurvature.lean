import AdS5CFT4.Moduli.D3Throat
import AdS5CFT4.Perturbative.PenroseCharts

/-! Shared signed-quadric Gauss calculation. Generalizes the projected
connection argument of 4/3 SphereGeometry from positive S⁷ to any
non-null signed level set of a constant diagonal ambient form. In
particular the two independent curvatures of the D3 throat follow
with opposite signs from the actual embedded AdS₅ and S⁵ metrics. -/
noncomputable section
namespace AdS5CFT4.Moduli.IIB
open Matrix Real Filter
open scoped BigOperators
abbrev V (n:ℕ) := Fin n→ℝ
variable {n:ℕ} (S:V n)
def g (x y:V n) := ∑i,S i*(x i*y i)
theorem g_symm (x y:V n) : g S x y=g S y x := by simp [g,mul_comm]
@[simp] theorem g_sub (x y z:V n) : g S x (y-z)=g S x y-g S x z := by
  simp [g,mul_sub,Finset.sum_sub_distrib]
@[simp] theorem g_smul (x y:V n) (a:ℝ) : g S x (a • y)=a*g S x y := by
  simp only [g,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; ring
@[simp] theorem g_sub_l (x y z:V n) : g S (x-y) z=g S x z-g S y z := by
  rw [g_symm S _ z,g_sub,g_symm S z x,g_symm S z y]
@[simp] theorem g_smul_l (x y:V n) (a:ℝ) : g S (a • x) y=a*g S x y := by
  rw [g_symm S _ y,g_smul,g_symm S y x]

theorem g_deriv {x y:ℝ→V n} {u w:V n} {t:ℝ}
    (hx:HasDerivAt x u t) (hy:HasDerivAt y w t) :
    HasDerivAt (fun z↦g S (x z) (y z)) (g S u (y t)+g S (x t) w) t := by
  unfold g; rw [←Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum; intro i _
  convert (((hasDerivAt_pi.mp hx i).fun_mul (hasDerivAt_pi.mp hy i)).const_mul (S i)) using 1
  ring

def proj (c:ℝ) (p x:V n) := x-(g S p x/c) • p
def dproj (c:ℝ) (p u x w:V n) :=
  proj S c p w-(g S u x/c) • p-(g S p x/c) • u
theorem proj_diff {p x:ℝ→V n} {u w:V n} {t:ℝ} (c:ℝ)
    (hp:HasDerivAt p u t) (hx:HasDerivAt x w t) :
    HasDerivAt (fun s↦proj S c (p s) (x s)) (dproj S c (p t) u (x t) w) t := by
  apply hasDerivAt_pi.mpr; intro i
  have d:=(hasDerivAt_pi.mp hx i).fun_sub (((g_deriv S hp hx).div_const c).fun_mul (hasDerivAt_pi.mp hp i))
  convert d using 1 <;> first | rfl | (simp [dproj,proj]; ring)

theorem tangent_normal {p W:ℝ→V n} {u y:V n} {t:ℝ} (hp:HasDerivAt p u t)
    (hW:HasDerivAt W y t) (hw:∀s,g S (p s) (W s)=0) : g S (p t) y= -g S u (W t) := by
  have h:=(g_deriv S hp hW).deriv; simp_rw [hw] at h; simp at h; linarith

theorem projected_metric (c:ℝ) (p u v u' v':V n) (hu:g S p u=0) (hv:g S p v=0) :
    g S (proj S c p u') v+g S u (proj S c p v')=g S u' v+g S u v' := by
  simp [proj,g_symm S u p,hu,hv]

theorem projected_torsion (c:ℝ) (p u v U V':V n) (hU:g S p U = -g S u v)
    (hV:g S p V'= -g S v u) : proj S c p U-proj S c p V'=U-V' := by
  simp only [proj,hU,hV,g_symm S v u]; abel

theorem projected_dproj {c:ℝ} (hc:c≠0) {p u:V n} (hp:g S p p=c) (hu:g S p u=0) (v w:V n) :
    proj S c p (dproj S c p u v w)=proj S c p w-(g S p v/c) • u := by
  ext i
  simp [proj,dproj,hp,hu,hc]; ring

def curv (c:ℝ) (p u v U W st ts:V n) := proj S c p (dproj S c p u W st)-
  proj S c p (dproj S c p v U ts)

theorem projected_curvature {c:ℝ} (hc:c≠0) {p u v z U W st ts:V n} (hp:g S p p=c)
    (hu:g S p u=0) (hv:g S p v=0) (hU:g S p U= -g S u z) (hW:g S p W= -g S v z)
    (hC:st=ts) : curv S c p u v U W st ts=(g S v z/c) • u-(g S u z/c) • v := by
  rw [curv,projected_dproj S hc hp hu,projected_dproj S hc hp hv,hU,hW,hC]
  ext i; simp; ring

/-- Genuine differentiated pullback connection on a parametrized surface.
The mixed partials coincide for C² sections and need only exist as the
equal first jets shown here. -/
theorem surface_curvature {c:ℝ} (hc:c≠0) (X W:ℝ→ℝ→V n) {u v P Q T:V n}
    (hp:g S (X 0 0) (X 0 0)=c) (hu:g S (X 0 0) u=0) (hv:g S (X 0 0) v=0)
    (hW:∀s t,g S (X s t) (W s t)=0)
    (dx:HasDerivAt (fun s↦X s 0) u 0) (dy:HasDerivAt (X 0) v 0)
    (wx:HasDerivAt (fun s↦W s 0) P 0) (wy:HasDerivAt (W 0) Q 0)
    (xy:HasDerivAt (fun s↦deriv (W s) 0) T 0)
    (yx:HasDerivAt (fun t↦deriv (fun s↦W s t) 0) T 0) :
    proj S c (X 0 0) (deriv (fun s↦proj S c (X s 0) (deriv (W s) 0)) 0)-
    proj S c (X 0 0) (deriv (fun t↦proj S c (X 0 t) (deriv (fun s↦W s t) 0)) 0)=
    (g S v (W 0 0)/c) • u-(g S u (W 0 0)/c) • v := by
  rw [(proj_diff S c dx xy).deriv,(proj_diff S c dy yx).deriv,wx.deriv,wy.deriv]
  exact projected_curvature S hc hp hu hv
    (tangent_normal S (p:=fun s↦X s 0) (W:=fun s↦W s 0) dx wx (fun s↦hW s 0))
    (tangent_normal S dy wy (hW 0)) rfl

#print axioms surface_curvature
end AdS5CFT4.Moduli.IIB
