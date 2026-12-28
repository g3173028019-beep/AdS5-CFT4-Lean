import AdS5CFT4.Perturbative.MHVBoxParameter
import AdS5CFT4.Perturbative.SpinVariationBoundary

/-! # Three independent face fluxes of the compact Feynman-parameter cube

Continuous extension is used only to simplify Fubini; the original face
normal derivative, not the derivative of a clamped extension, is integrated.
No condition is imposed on the unphysical outside of the parameter cube. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FourCusp.Box
open Real Set MeasureTheory Function LongWave
open scoped Interval
set_option linter.unusedSimpArgs false

def clip (x : ℝ) :=max 0 (min 1 x)
theorem cclip : Continuous clip:=continuous_const.max (continuous_const.min continuous_id)
theorem clip_in (x : ℝ) : clip x∈Icc 0 1:=⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
theorem clip_eq {x : ℝ} (X : x∈uIcc 0 1) : clip x=x:=by rw [uIcc_of_le (by norm_num)] at X;exact (max_eq_right (X.1.trans_eq (min_eq_right X.2).symm)).trans (min_eq_right X.2)
abbrev Cubef := ℝ→ℝ→ℝ→ℝ
def extf (f : Cubef) (r x y : ℝ) :=f (clip r) (clip x) (clip y)
def pack (f : Cubef) := fun p : (ℝ×ℝ)×ℝ=>f p.1.1 p.1.2 p.2
abbrev Nice (f : Cubef) := Continuous (pack (extf f))
def cube (f : Cubef) :=∫r in (0:ℝ)..1,∫x in (0:ℝ)..1,∫y in (0:ℝ)..1,f r x y
theorem cube_congr {f g : Cubef} (C : ∀r∈uIcc 0 1,∀x∈uIcc 0 1,∀y∈uIcc 0 1,f r x y=g r x y) : cube f=cube g:=
  intervalIntegral.integral_congr (fun r R=>intervalIntegral.integral_congr (fun x X=>intervalIntegral.integral_congr (C r R x X)))
theorem unchanged (f : Cubef) : cube (extf f)=cube f:=cube_congr (by intro r R x X y Y;simp [extf,clip_eq R,clip_eq X,clip_eq Y])

theorem swap2 {f : ℝ→ℝ→ℝ} (C : Continuous f.uncurry) :
    (∫x in (0:ℝ)..1,∫y in (0:ℝ)..1,f x y)=∫y in (0:ℝ)..1,∫x in (0:ℝ)..1,f x y:=by
  apply intervalIntegral_intervalIntegral_swap;apply (C.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
  exact Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc

theorem swap23 (f : Cubef) (F : Nice f) : cube f=cube (fun r y x=>f r x y):=by
  rw [←unchanged f,←unchanged (fun r y x=>f r x y)]
  apply intervalIntegral.integral_congr;intro r _;apply swap2
  exact F.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
theorem swap12 (f : Cubef) (F : Nice f) : cube f=cube (fun x r y=>f r x y):=by
  rw [←unchanged f,←unchanged (fun x r y=>f r x y)]
  apply swap2;exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f:=fun p : ℝ×ℝ=>extf f p.1 p.2) F 0 1
theorem perm12 (f : Cubef) (F : Nice f) : Nice (fun x r y=>f r x y):=F.comp ((continuous_fst.snd.prodMk continuous_fst.fst).prodMk continuous_snd)
theorem rotate (f : Cubef) (F : Nice f) : cube f=cube (fun x y r=>f r x y):=(swap12 _ F).trans (swap23 _ (perm12 _ F))

theorem cube_add (f g : Cubef) (F : Nice f) (G : Nice g) : cube (fun r x y=>f r x y+g r x y)=cube f+cube g:=by
  rw [←unchanged (fun r x y=>f r x y+g r x y),←unchanged f,←unchanged g]
  let F₁ (r x : ℝ) :=∫y in (0:ℝ)..1,extf f r x y
  let G₁ (r x : ℝ) :=∫y in (0:ℝ)..1,extf g r x y
  have p (r x : ℝ) : Continuous (extf f r x):=F.comp ((continuous_const (y:=(r,x))).prodMk continuous_id)
  have q (r x : ℝ) : Continuous (extf g r x):=G.comp ((continuous_const (y:=(r,x))).prodMk continuous_id)
  have s (r x : ℝ) : (∫y in (0:ℝ)..1,extf (fun r x y=>f r x y+g r x y) r x y)=F₁ r x+G₁ r x:=
    intervalIntegral.integral_add ((p r x).intervalIntegrable _ _) ((q r x).intervalIntegrable _ _)
  unfold cube;simp only [s]
  exact slab_plus 1 F₁ G₁ (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f:=fun p : ℝ×ℝ=>extf f p.1 p.2) F 0 1)
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f:=fun p : ℝ×ℝ=>extf g p.1 p.2) G 0 1)

theorem cube_mul (k : ℝ) (f : Cubef) : cube (fun r x y=>k*f r x y)=k*cube f:=by
  unfold cube;simp only [intervalIntegral.integral_const_mul]

theorem faceFTC (f df : Cubef) (C : Nice df)
    (D : ∀r∈Icc 0 1,∀x∈Icc 0 1,∀y∈Icc 0 1,HasDerivAt (f r x) (df r x y) y) :
    cube df=∫r in (0:ℝ)..1,∫x in (0:ℝ)..1, f r x 1-f r x 0:=by
  unfold cube;apply intervalIntegral.integral_congr;intro r R;apply intervalIntegral.integral_congr;intro x X
  have c : Continuous (extf df r x):=C.comp ((continuous_const (y:=(r,x))).prodMk continuous_id)
  have i : IntervalIntegrable (df r x) volume 0 1:=by
    apply (c.intervalIntegrable 0 1).congr_uIoo;intro y Y
    rw [extf,clip_eq R,clip_eq X,clip_eq (uIoo_subset_uIcc_self Y)]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ i
  intro y Y;exact D r (by simpa using R) x (by simpa using X) y (by simpa using Y)

end AdS5CFT4.Perturbative.FourCusp.Box
#print axioms AdS5CFT4.Perturbative.FourCusp.Box.rotate
#print axioms AdS5CFT4.Perturbative.FourCusp.Box.faceFTC
