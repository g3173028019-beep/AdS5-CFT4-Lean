import AdS5CFT4.Moduli.D3ProbeQuartic

/-! All six independent components of a constant Euclidean electromagnetic
field strength (a two-form on a four-dimensional worldvolume). The
coordinate-free quartic combination is read from the *full* 4×4 DBI
determinant, not inferred by polarizing the one-magnetic-field answer.
The Hodge orientation is e⁰∧e¹∧e²∧e³. -/
noncomputable section
namespace AdS5CFT4.Moduli.Probe4
open Matrix Filter
open scoped Topology Matrix

structure F2 where
  f01 : ℝ
  f02 : ℝ
  f03 : ℝ
  f12 : ℝ
  f13 : ℝ
  f23 : ℝ

def F2.matrix (F:F2) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0,F.f01,F.f02,F.f03;-F.f01,0,F.f12,F.f13;
     -F.f02,-F.f12,0,F.f23;-F.f03,-F.f13,-F.f23,0]
def F2.hodge (F:F2) : F2 := ⟨F.f23,-F.f13,F.f12,F.f03,-F.f02,F.f01⟩
def F2.pf (F:F2) := F.f01*F.f23-F.f02*F.f13+F.f03*F.f12
def F2.scalar (F:F2) := F.f01^2+F.f02^2+F.f03^2+F.f12^2+F.f13^2+F.f23^2
def F2.contract (F G:F2) := ∑i,∑j,F.matrix i j*G.matrix i j
def invariant (F:F2) := ((F.contract F)^2-(F.contract F.hodge)^2)/4
def fluxBlock (a s:ℝ) (F:F2) : Matrix (Fin 4) (Fin 4) ℝ := diagonal (fun _↦a)+s • F.matrix

theorem contractions (F:F2) : F.contract F=2*F.scalar ∧ F.contract F.hodge=4*F.pf := by
  constructor <;> simp [F2.contract,F2.matrix,F2.hodge,F2.scalar,F2.pf,Fin.sum_univ_succ] <;> ring

theorem full_euclidean_determinant (a s:ℝ) (F:F2) :
    (fluxBlock a s F).det=a^4+a^2*s^2*F.scalar+s^4*F.pf^2 := by
  simp only [fluxBlock,Matrix.det_succ_row_zero,Fin.sum_univ_succ,
    Matrix.submatrix_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.diagonal_apply,smul_eq_mul,
    F2.matrix,F2.scalar,F2.pf,Fin.succAbove_zero]
  norm_num [Fin.succAbove,Matrix.det_fin_zero]
  ring

theorem invariant_squares (F:F2) :
    invariant F=(F.scalar+2*F.pf)*(F.scalar-2*F.pf) ∧
    F.scalar+2*F.pf=(F.f01+F.f23)^2+(F.f02-F.f13)^2+(F.f03+F.f12)^2 ∧
    F.scalar-2*F.pf=(F.f01-F.f23)^2+(F.f02+F.f13)^2+(F.f03-F.f12)^2 := by
  obtain ⟨a,b⟩:=contractions F
  simp only [invariant,a,b,F2.scalar,F2.pf]; constructor <;> (try constructor) <;> ring

def planarF (a b:ℝ) : F2 := ⟨a,0,0,0,0,b⟩
theorem invariant_planar (a b:ℝ) : invariant (planarF a b)=(a^2-b^2)^2 := by
  rw [(invariant_squares _).1]; simp [planarF,F2.scalar,F2.pf]; ring

def euclideanLag (T h s:ℝ) (F:F2) :=
  T*(h⁻¹-Real.sqrt (fluxBlock (Real.sqrt h)⁻¹ s F).det)
def flatSubtracted (T h k s:ℝ) (F:F2) := euclideanLag T h (k*s) F-euclideanLag T 1 (k*s) F

theorem reduced_lagrangian {h:ℝ} (hh:0<h) (T s:ℝ) (F:F2) :
    euclideanLag T h s F=T/h*(1-Real.sqrt (1+h*s^2*F.scalar+(h*s^2*F.pf)^2)) := by
  rw [euclideanLag,full_euclidean_determinant]
  have hp:=Real.sqrt_pos.mpr hh; have hsq:=Real.sq_sqrt hh.le
  have e : (Real.sqrt h)⁻¹^4+(Real.sqrt h)⁻¹^2*s^2*F.scalar+s^4*F.pf^2 =
       (1+h*s^2*F.scalar+(h*s^2*F.pf)^2)/h^2 := by
    field_simp [hp.ne',hh.ne']; rw [←hsq]; simp only [Real.sqrt_sq hp.le]; ring
  rw [e,Real.sqrt_div' _ (sq_nonneg h),Real.sqrt_sq hh.le]; ring

theorem euclidean_quartic {h:ℝ} (hh:0<h) (T k:ℝ) (F:F2) :
    Tendsto (fun s↦(euclideanLag T h (k*s) F+T*(k*s)^2*F.scalar/2)/s^4) (𝓝[≠] 0)
      (𝓝 (T*h*k^4*invariant F/8)) := by
  let x:=fun s:ℝ↦h*(k*s)^2
  let g:=fun s:ℝ↦T*h*k^4*invariant F/(4*(1+x s*F.scalar/2+Real.sqrt
    (1+x s*F.scalar+(x s*F.pf)^2)))
  have hx : Continuous x := by unfold x; fun_prop
  have n : ∀ᶠ s in 𝓝[≠] (0:ℝ),0<1+x s*F.scalar+(x s*F.pf)^2 :=
    (show 𝓝[≠] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds) ((show ContinuousAt (fun s↦1+x s*F.scalar+(x s*F.pf)^2) 0 by fun_prop)
      (Ioi_mem_nhds (show 0<1+x 0*F.scalar+(x 0*F.pf)^2 by simp [x])))
  have cz : ContinuousAt g 0 := by unfold g; fun_prop (disch:=simp [x])
  have g0 : g 0=T*h*k^4*invariant F/8 := by simp [g,x]; ring
  rw [←g0]; apply cz.continuousWithinAt.tendsto.congr'
  filter_upwards [n,self_mem_nhdsWithin] with s n hs
  let w:=Real.sqrt (1+x s*F.scalar+(x s*F.pf)^2)
  have wpos : 0<w := Real.sqrt_pos.mpr n
  have w2 : w^2=1+x s*F.scalar+(x s*F.pf)^2 := Real.sq_sqrt n.le
  have fpos : 0≤F.scalar := by unfold F2.scalar; positivity
  have xpos : 0≤x s := by unfold x; positivity
  have den : 1+x s*F.scalar/2+w≠0 := by positivity
  have s0 : s≠0 := hs
  have eqn : (1+x s*F.scalar/2-w)*(1+x s*F.scalar/2+w)=(x s)^2*invariant F/4 := by
    rw [(invariant_squares F).1]; nlinarith only [w2]
  have q := (eq_div_iff den).mpr eqn
  rw [reduced_lagrangian hh]
  change T*h*k^4*invariant F/(4*(1+x s*F.scalar/2+w))=(T/h*(1-w)+T*(k*s)^2*F.scalar/2)/s^4
  rw [show T/h*(1-w)+T*(k*s)^2*F.scalar/2=T/h*(1+x s*F.scalar/2-w) by unfold x; field_simp <;> ring,q]
  unfold x at *; field_simp [den,hh.ne',s0] <;> ring

theorem euclidean_interaction_limit {h:ℝ} (hh:0<h) (T k:ℝ) (F:F2) :
    Tendsto (fun s↦flatSubtracted T h k s F/s^4) (𝓝[≠] 0) (𝓝 (T*(h-1)*k^4*invariant F/8)) := by
  have e:=(euclidean_quartic hh T k F).sub (euclidean_quartic (by norm_num:0<(1:ℝ)) T k F)
  convert e using 1
  · funext s; unfold flatSubtracted; ring
  · ring

#print axioms full_euclidean_determinant
#print axioms euclidean_interaction_limit
end AdS5CFT4.Moduli.Probe4
