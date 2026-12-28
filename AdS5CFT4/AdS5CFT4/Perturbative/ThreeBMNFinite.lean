import AdS5CFT4.Perturbative.ThreeBMNImplicit
import AdS5CFT4.Perturbative.BMNPlaneWave

/-! # Exact periodic three-root families at every sufficiently large integer length

Two implicit equations imply the third by multiplication of the genuine contact
factors, whose nonvanishing follows from the separated limiting modes. The
root product is exactly one even before taking the limit. -/
noncomputable section
namespace AdS5CFT4.Perturbative.ThreeMagnon.BMN3
open Complex Filter
open scoped Topology
set_option linter.unusedSimpArgs false

def step (n : ℕ) : ℂ := ((n+4:ℕ):ℂ)⁻¹
def root (n : ℕ) (x : ℂ) := Complex.exp (step n*x)

theorem step_ne (n : ℕ) : step n≠0 := inv_ne_zero (by exact_mod_cast (show n+4≠0 by omega))
theorem step_lim : Tendsto step atTop (𝓝 0) := by
  have t:=(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 3)
  have r : Tendsto (fun n : ℕ=>(1:ℝ)/((n+4:ℕ):ℝ)) atTop (𝓝 0) := by
    convert t using 1
    ext n
    simp [Function.comp_def]
    ring
  change Tendsto (fun n : ℕ=>((n+4:ℕ):ℂ)⁻¹) atTop (𝓝 0)
  simpa [step,Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp r

theorem power_root (n : ℕ) (x : ℂ) : root n x^(n+4)=Complex.exp x := by
  rw [root,←Complex.exp_natCast_mul];congr 1
  unfold step
  have H : ((n+4:ℕ):ℂ)≠0 := by exact_mod_cast (show n+4≠0 by omega)
  field_simp

theorem level_root (n : ℕ) (p : P) : root n p.1*root n p.2*root n (third p)=1 := by
  rw [root,root,root,←Complex.exp_add,←Complex.exp_add]
  convert Complex.exp_zero using 2
  unfold third;ring

structure Regular (h : ℂ) (p : P) : Prop where
  ab : reg h p.1 p.2≠0
  ba : reg h p.2 p.1≠0
  ac : reg h p.1 (third p)≠0
  ca : reg h (third p) p.1≠0
  bc : reg h p.2 (third p)≠0
  cb : reg h (third p) p.2≠0

theorem reg_lim {α : Type*} {l : Filter α} {h x y : α→ℂ} {a b : ℂ}
    (H : Tendsto h l (𝓝 0)) (X : Tendsto x l (𝓝 a)) (Y : Tendsto y l (𝓝 b)) :
    Tendsto (fun t=>reg (h t) (x t) (y t)) l (𝓝 (b-a)) := by
  let F : Domain→ℂ := fun p=>reg p.1 p.2.1 p.2.2
  have C : ContDiffAt ℂ 1 F (0,a,b):=reg_smooth contDiffAt_fst (contDiffAt_fst.comp _ contDiffAt_snd)
    (contDiffAt_snd.comp _ contDiffAt_snd)
  simpa [F,Function.comp_def] using C.continuousAt.tendsto.comp (H.prodMk_nhds (X.prodMk_nhds Y))

theorem eventually_regular {α : Type*} {l : Filter α} {h : α→ℂ} {f : α→P} {p : P}
    (H : Tendsto h l (𝓝 0)) (F : Tendsto f l (𝓝 p)) (hp : separated p) :
    ∀ᶠ n in l, Regular (h n) (f n) := by
  have A := F.fst_nhds
  have B := F.snd_nhds
  have C : Tendsto (fun n=>third (f n)) l (𝓝 (third p)) := by simpa [third] using A.neg.sub B
  have nz {a b : ℂ} {x y : α→ℂ} (X : Tendsto x l (𝓝 a)) (Y : Tendsto y l (𝓝 b)) (d : b≠a) :
      ∀ᶠ n in l,reg (h n) (x n) (y n)≠0 := (reg_lim H X Y).eventually_ne (sub_ne_zero.mpr d)
  filter_upwards [nz A B hp.1.symm,nz B A hp.1,nz A C hp.2.2,nz C A hp.2.2.symm,
    nz B C hp.2.1.symm,nz C B hp.2.1] with n a b c d e f
  exact ⟨a,b,c,d,e,f⟩

theorem third_equation {h : ℂ} {p : P} (r : Regular h p) (s : sys (h,p)=0) :
    eqOne h (third p) p.1 p.2=0 := by
  have a:=congrArg Prod.fst s
  have b:=congrArg Prod.snd s
  change Complex.exp p.1 - _=0 at a
  change Complex.exp p.2 - _=0 at b
  rw [sub_eq_zero] at a b
  unfold eqOne
  apply sub_eq_zero.mpr
  apply mul_left_cancel₀ (mul_ne_zero (Complex.exp_ne_zero p.1) (Complex.exp_ne_zero p.2))
  calc
    Complex.exp p.1*Complex.exp p.2*Complex.exp (third p) = 1 := by
      rw [←Complex.exp_add,←Complex.exp_add]; convert Complex.exp_zero using 2;unfold third;ring
    _ = Complex.exp p.1*Complex.exp p.2*((reg h (third p) p.1/reg h p.1 (third p))*(reg h (third p) p.2/reg h p.2 (third p))) := by
      rw [a,b];dsimp only;field_simp [r.ab,r.ba,r.ac,r.ca,r.bc,r.cb]

theorem concrete_quant (n : ℕ) (x y z : ℂ) (d : reg (step n) y x≠0) (e : reg (step n) z x≠0)
    (Q : eqOne (step n) x y z=0) : quant (n+4) (root n x) (root n y) (root n z) := by
  unfold eqOne at Q
  field_simp [d,e] at Q
  rw [quant,power_root]
  simp only [root,clear_contact]
  linear_combination (step n)^2*Q

def solution (n : ℕ) (p : P) : Prop :=
  quant (n+4) (root n p.1) (root n p.2) (root n (third p)) ∧
  quant (n+4) (root n p.2) (root n (third p)) (root n p.1) ∧
  quant (n+4) (root n (third p)) (root n p.1) (root n p.2)

theorem solve_regular {n : ℕ} {p : P} (r : Regular (step n) p) (s : sys (step n,p)=0) :
    solution n p :=
  ⟨concrete_quant _ _ _ _ r.ba r.ca (congrArg Prod.fst s),
    concrete_quant _ _ _ _ r.cb r.ab (congrArg Prod.snd s),
    concrete_quant _ _ _ _ r.ac r.bc (third_equation r s)⟩

theorem finite_roots {p : P} (hp : separated p) (a : Complex.exp p.1=1) (b : Complex.exp p.2=1) :
    ∃ f : ℕ→P, Tendsto f atTop (𝓝 p) ∧ ∀ᶠ n in atTop,solution n (f n) := by
  obtain ⟨f,H,F⟩:=branch hp a b
  refine ⟨f ∘ step,H.comp step_lim,?_⟩
  filter_upwards [step_lim.eventually F,eventually_regular step_lim (H.comp step_lim) hp] with n s r
  exact solve_regular r s

def modeX (m : ℤ) : ℂ := (m:ℂ)*(2*Real.pi*Complex.I)

theorem mode_injective : Function.Injective modeX := by
  intro m n e
  have k : (2*(Real.pi:ℂ)*Complex.I)≠0 := by simp [Real.pi_ne_zero]
  exact_mod_cast mul_right_cancel₀ k e

end AdS5CFT4.Perturbative.ThreeMagnon.BMN3
#print axioms AdS5CFT4.Perturbative.ThreeMagnon.BMN3.finite_roots
