import AdS5CFT4.Perturbative.ThreeMagnonBetheTrace
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # Existence of genuine separated three-magnon BMN branches

With h=1/L and roots exp(hx), the contact polynomial D has a simple common
factor h. Its divided difference is holomorphic at h=0 and there equals y−x.
We enforce level matching x+y+z=0 identically, and solve two *actual* Bethe
equations via the implicit function theorem at arbitrary distinct modes.
The two interaction ratios tend to 1 together; the partial Jacobian is the
identity, not an assumed nondegeneracy of an interacting Bethe solution. -/
noncomputable section
namespace AdS5CFT4.Perturbative.ThreeMagnon.BMN3
open Complex Filter
open scoped Topology
set_option linter.unusedSimpArgs false
abbrev P := Prod ℂ ℂ
abbrev Domain := Prod ℂ P

def third (p : P) : ℂ := -p.1-p.2
def separated (p : P) : Prop := p.1≠p.2 ∧ p.2≠third p ∧ third p≠p.1
def expRel := dslope Complex.exp 0
def reg (h x y : ℂ) : ℂ := (x+y)*expRel (h*(x+y))-2*x*expRel (h*x)

theorem rel_eq (z : ℂ) : z*expRel z=Complex.exp z-1 := by
  simpa [expRel,smul_eq_mul] using sub_smul_dslope Complex.exp 0 z

@[simp] theorem rel_zero : expRel 0=1 := by simp [expRel,Complex.deriv_exp]
@[simp] theorem reg_zero (x y : ℂ) : reg 0 x y=y-x := by simp [reg];ring

theorem clear_contact (h x y : ℂ) :
    D (Complex.exp (h*x)) (Complex.exp (h*y))=h*reg h x y := by
  unfold D reg
  rw [←Complex.exp_add,←mul_add]
  linear_combination (2*rel_eq (h*x))-rel_eq (h*(x+y))

def eqOne (h x y z : ℂ) : ℂ := Complex.exp x -
     (reg h x y / reg h y x)*(reg h x z / reg h z x)
def sys (w : Domain) : P :=
  (eqOne w.1 w.2.1 w.2.2 (third w.2),eqOne w.1 w.2.2 (third w.2) w.2.1)

theorem slice_one {x y z : ℂ} (hxy : x≠y) (hxz : x≠z) :
    eqOne 0 x y z=Complex.exp x-1 := by
  simp only [eqOne,reg_zero]
  field_simp [sub_ne_zero.mpr hxy,sub_ne_zero.mpr hxz]
  ring

theorem slice (p : P) (h : separated p) : sys (0,p)=(Complex.exp p.1-1,Complex.exp p.2-1) := by
  exact Prod.ext (slice_one h.1 h.2.2.symm) (slice_one h.2.1 h.1.symm)

theorem sep_near {p : P} (h : separated p) : ∀ᶠ q in 𝓝 p,separated q := by
  have u : Continuous fun q : P=>third q := by unfold third;fun_prop
  have neq (f g : P→ℂ) (F : Continuous f) (G : Continuous g) (e : f p≠g p) :
      ∀ᶠ q in 𝓝 p, f q≠g q := ((F.sub G).continuousAt.eventually_ne (sub_ne_zero.mpr e)).mono
        fun _ h=>sub_ne_zero.mp h
  exact (neq _ _ continuous_fst continuous_snd h.1).and
    ((neq _ _ continuous_snd u h.2.1).and (neq _ _ u continuous_fst h.2.2))

theorem rel_smooth (z : ℂ) : ContDiffAt ℂ 1 expRel z := by
  exact ((show AnalyticAt ℂ Complex.exp z by fun_prop).dslope 0).contDiffAt

theorem reg_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {h x y : E→ℂ} {s : E} (a : ContDiffAt ℂ 1 h s) (b : ContDiffAt ℂ 1 x s) (c : ContDiffAt ℂ 1 y s) :
    ContDiffAt ℂ 1 (fun p=>reg (h p) (x p) (y p)) s := by
  unfold reg
  exact ((b.add c).mul ((rel_smooth _).comp s (a.mul (b.add c)))).sub
    ((contDiffAt_const.mul b).mul ((rel_smooth _).comp s (a.mul b)))

theorem system_smooth {p : P} (hp : separated p) : ContDiffAt ℂ 1 sys (0,p) := by
  let a : Domain →ℂ := fun s=>s.2.1
  let b : Domain →ℂ := fun s=>s.2.2
  let c : Domain →ℂ := fun s=>third s.2
  let t : Domain →ℂ := Prod.fst
  have A : ContDiffAt ℂ 1 a (0,p) := by dsimp [a];fun_prop
  have B : ContDiffAt ℂ 1 b (0,p) := by dsimp [b];fun_prop
  have C : ContDiffAt ℂ 1 c (0,p) := by dsimp [c,third];fun_prop
  have T : ContDiffAt ℂ 1 t (0,p) := contDiffAt_fst
  have row {x y z : Domain→ℂ} (X : ContDiffAt ℂ 1 x (0,p)) (Y : ContDiffAt ℂ 1 y (0,p))
      (Z : ContDiffAt ℂ 1 z (0,p)) (xy : x (0,p)≠y (0,p)) (xz : x (0,p)≠z (0,p)) :
      ContDiffAt ℂ 1 (fun s=>eqOne s.1 (x s) (y s) (z s)) (0,p) := by
    unfold eqOne
    exact (Complex.contDiff_exp.contDiffAt.comp _ X).sub
      (((reg_smooth T X Y).div (reg_smooth T Y X) (by simpa [t] using sub_ne_zero.mpr xy)).mul
       ((reg_smooth T X Z).div (reg_smooth T Z X) (by simpa [t] using sub_ne_zero.mpr xz)))
  exact (row A B C hp.1 hp.2.2.symm).prodMk (row B C A hp.2.1 hp.1.symm)

private theorem der0 {p : P} (hp : separated p) (e₁ : Complex.exp p.1=1) (e₂ : Complex.exp p.2=1) :
    HasFDerivAt (fun q : P=>sys (0,q)) (ContinuousLinearMap.id ℂ P) p := by
  apply (show (fun q : P=>sys (0,q)) =ᶠ[𝓝 p] (fun q : P=>(Complex.exp q.1-1,Complex.exp q.2-1)) from
    (sep_near hp).mono fun q h=>slice q h).hasFDerivAt_iff.mpr
  have scalar (v : ℂ) (e : Complex.exp v=1) :
      HasFDerivAt (fun z : ℂ=>Complex.exp z-1) (ContinuousLinearMap.id ℂ ℂ) v := by
    have d : HasDerivAt (fun z : ℂ=>Complex.exp z-1) 1 v := by simpa [e] using (Complex.hasDerivAt_exp v).sub_const 1
    convert d.hasFDerivAt using 1
    ext
    simp
  have d := ((scalar p.1 e₁).comp p hasFDerivAt_fst).prodMk ((scalar p.2 e₂).comp p hasFDerivAt_snd)
  exact d

/-- No root-existence input at any finite length: a continuous local solution
of the exact rescaled scattering equations is constructed near h=0. -/
theorem branch {p : P} (hp : separated p) (e₁ : Complex.exp p.1=1) (e₂ : Complex.exp p.2=1) :
    ∃ f : ℂ→P,Tendsto f (𝓝 0) (𝓝 p) ∧ ∀ᶠ h in 𝓝 (0:ℂ),sys (h,f h)=0 := by
  have C:=system_smooth hp
  let d:=fderiv ℂ sys (0,p)
  have D : HasFDerivAt sys d (0,p):=(C.differentiableAt one_ne_zero).hasFDerivAt
  have S:=C.hasStrictFDerivAt D one_ne_zero
  let e:=ContinuousLinearMap.inr ℂ ℂ P
  have A : HasFDerivAt (fun q=>sys (e q)) (d.comp e) p := D.comp p e.hasFDerivAt
  have eq : d.comp e=ContinuousLinearMap.id ℂ P := A.unique (der0 hp e₁ e₂)
  have inv : (d.comp e).IsInvertible := by rw [eq];exact ⟨ContinuousLinearEquiv.refl ℂ P,rfl⟩
  refine ⟨_,S.tendsto_implicitFunctionOfProdDomain inv,?_⟩
  have g:=S.eventually_apply_implicitFunctionOfProdDomain inv
  have z : sys (0,p)=(0:P) := by rw [slice p hp,e₁,e₂];simp
  simpa only [z] using g

end AdS5CFT4.Perturbative.ThreeMagnon.BMN3
#print axioms AdS5CFT4.Perturbative.ThreeMagnon.BMN3.branch
