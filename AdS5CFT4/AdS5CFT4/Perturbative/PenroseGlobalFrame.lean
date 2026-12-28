import AdS5CFT4.Perturbative.PenroseCharts

/-! # Pullback of the ambient quadric and round sphere in global coordinates

A pair (a,b) is rotated by the actual circular angle. In the first embedding
it supplies the two ambient times; in the second the first two Euclidean
coordinates. The four remaining directions have actual unit-vector angular
data. Unlike assuming metric components, this computes both induced forms. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Penrose
open AdS5CFT4.Moduli
open scoped BigOperators
set_option linter.unusedSimpArgs false

def turnA (t a b : ℝ) := a*Real.cos t-b*Real.sin t
def turnB (t a b : ℝ) := a*Real.sin t+b*Real.cos t

theorem turn_dot (t a b c d : ℝ) :
    turnA t a b*turnA t c d + turnB t a b*turnB t c d = a*c+b*d := by
  unfold turnA turnB
  linear_combination (a*c+b*d)*(Real.sin_sq_add_cos_sq t)

theorem d4_polar (r s a b : ℝ) (n v w : Four) (hn : d4 n n=1)
    (hv : d4 n v=0) (hw : d4 n w=0) :
    d4 (rvec r a n v) (rvec s b n w) = a*b+r*s*d4 v w := by
  have h : d4 v n=0 := (d4_symm v n).trans hv
  calc
    _ = a*b*d4 n n+a*s*d4 n w+r*b*d4 v n+r*s*d4 v w := by
      simp only [d4,rvec,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [hn,hw,h]; ring

def sixAmb (u v : ℝ) (s : Four) : Amb :=
  ⟨u+s 0,u-s 0,Fin.cons v (Fin.tail s)⟩

theorem sixAmb_pair (u v U V : ℝ) (s z : Four) :
    amb (sixAmb u v s) (sixAmb U V z) = -u*U-v*V+d4 s z := by
  unfold amb sixAmb minkowski4 d4
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ (fun i : Fin 4 => s i*z i)]
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.tail,Fin.succ_ne_zero,ite_false,ite_true,
    one_mul,neg_one_mul]
  ring

def hyperFrame (t : ℝ) (n : Four) (a b c r : ℝ) (v : Four) : Amb :=
  sixAmb (turnA t a b) (turnB t a b) (rvec r c n v)

theorem hyperFrame_pair (t : ℝ) (n : Four) (a b c r A B C s : ℝ)
    (v w : Four) (hn : d4 n n=1) (hv : d4 n v=0) (hw : d4 n w=0) :
    amb (hyperFrame t n a b c r v) (hyperFrame t n A B C s w) =
      -(a*A+b*B)+c*C+r*s*d4 v w := by
  rw [hyperFrame,hyperFrame,sixAmb_pair,d4_polar _ _ _ _ _ _ _ hn hv hw]
  linarith [turn_dot t a b A B]

def globalPoint (t ρ : ℝ) (n : Four) : Amb :=
  hyperFrame t n (Real.cosh ρ) 0 (Real.sinh ρ) 0 0

def globalV (t ρ : ℝ) (n : Four) (v : GlobalVel) : Amb :=
  hyperFrame t n (Real.sinh ρ*v.dρ) (Real.cosh ρ*v.dt) (Real.cosh ρ*v.dρ) (Real.sinh ρ) v.dn

theorem d4_zero (n : Four) : d4 n 0=0 := by simp [d4]

theorem globalPoint_quadric (t ρ : ℝ) (n : Four) (hn : d4 n n=1) :
    amb (globalPoint t ρ n) (globalPoint t ρ n) = -1 := by
  rw [globalPoint,hyperFrame_pair _ _ _ _ _ _ _ _ _ _ _ _ hn (d4_zero n) (d4_zero n)]
  nlinarith [Real.cosh_sq_sub_sinh_sq ρ]

theorem globalV_tangent (t ρ : ℝ) (n : Four) (v : GlobalVel) (hn : d4 n n=1)
    (hv : d4 n v.dn=0) : amb (globalPoint t ρ n) (globalV t ρ n v) = 0 := by
  rw [globalPoint,globalV,hyperFrame_pair _ _ _ _ _ _ _ _ _ _ _ _ hn (d4_zero n) hv]
  ring

theorem globalV_metric (t ρ : ℝ) (n : Four) (v w : GlobalVel) (hn : d4 n n=1)
    (hv : d4 n v.dn=0) (hw : d4 n w.dn=0) :
    amb (globalV t ρ n v) (globalV t ρ n w) =
      -Real.cosh ρ^2*v.dt*w.dt + v.dρ*w.dρ + Real.sinh ρ^2*d4 v.dn w.dn := by
  rw [globalV,globalV, hyperFrame_pair _ _ _ _ _ _ _ _ _ _ _ _ hn hv hw]
  linear_combination v.dρ*w.dρ*(Real.cosh_sq_sub_sinh_sq ρ)

def sixEucl (u v : ℝ) (s : Four) : D3Transverse :=
  WithLp.toLp 2 (Fin.cons u (Fin.cons v s))
theorem sixEucl_pair (u v U V : ℝ) (s z : Four) :
    inner ℝ (sixEucl u v s) (sixEucl U V z) = u*U+v*V+d4 s z := by
  simp only [sixEucl,PiLp.inner_apply,PiLp.toLp_apply,Real.inner_apply]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rw [add_assoc]
  rfl

def sphereFrame (ψ : ℝ) (k : Four) (a b c r : ℝ) (v : Four) : D3Transverse :=
  sixEucl (turnA ψ a b) (turnB ψ a b) (rvec r c k v)

theorem sphereFrame_pair (ψ : ℝ) (k : Four) (a b c r A B C s : ℝ)
    (v w : Four) (hk : d4 k k=1) (hv : d4 k v=0) (hw : d4 k w=0) :
    inner ℝ (sphereFrame ψ k a b c r v) (sphereFrame ψ k A B C s w) =
      a*A+b*B+c*C+r*s*d4 v w := by
  rw [sphereFrame,sphereFrame,sixEucl_pair,turn_dot,d4_polar _ _ _ _ _ _ _ hk hv hw]
  ring

def spherePoint (ψ θ : ℝ) (k : Four) : D3Transverse :=
  sphereFrame ψ k (Real.cos θ) 0 (Real.sin θ) 0 0
def sphereV (ψ θ : ℝ) (k : Four) (v : GlobalVel) : D3Transverse :=
  sphereFrame ψ k (-Real.sin θ*v.dθ) (Real.cos θ*v.dψ) (Real.cos θ*v.dθ) (Real.sin θ) v.dk

theorem spherePoint_unit (ψ θ : ℝ) (k : Four) (hk : d4 k k=1) :
    ‖spherePoint ψ θ k‖=1 := by
  have H := sphereFrame_pair ψ k (Real.cos θ) 0 (Real.sin θ) 0
    (Real.cos θ) 0 (Real.sin θ) 0 0 0 hk (d4_zero k) (d4_zero k)
  change inner ℝ (spherePoint ψ θ k) (spherePoint ψ θ k) = _ at H
  rw [real_inner_self_eq_norm_sq] at H
  nlinarith [norm_nonneg (spherePoint ψ θ k),Real.sin_sq_add_cos_sq θ]

def inSphere (ψ θ : ℝ) (k : Four) (hk : d4 k k=1) : FiveSphere :=
  ⟨spherePoint ψ θ k,mem_sphere_zero_iff_norm.mpr (spherePoint_unit ψ θ k hk)⟩

theorem sphereV_tangent (ψ θ : ℝ) (k : Four) (v : GlobalVel) (hk : d4 k k=1)
    (hv : d4 k v.dk=0) : sphereTangent (inSphere ψ θ k hk) (sphereV ψ θ k v) := by
  change inner ℝ (spherePoint ψ θ k) (sphereV ψ θ k v)=0
  rw [spherePoint,sphereV,sphereFrame_pair _ _ _ _ _ _ _ _ _ _ _ _ hk (d4_zero k) hv]
  ring

theorem sphereV_metric (ψ θ : ℝ) (k : Four) (v w : GlobalVel) (hk : d4 k k=1)
    (hv : d4 k v.dk=0) (hw : d4 k w.dk=0) :
    inner ℝ (sphereV ψ θ k v) (sphereV ψ θ k w) =
      Real.cos θ^2*v.dψ*w.dψ + v.dθ*w.dθ + Real.sin θ^2*d4 v.dk w.dk := by
  rw [sphereV,sphereV,sphereFrame_pair _ _ _ _ _ _ _ _ _ _ _ _ hk hv hw]
  linear_combination v.dθ*w.dθ*(Real.sin_sq_add_cos_sq θ)

end AdS5CFT4.Perturbative.Penrose
#print axioms AdS5CFT4.Perturbative.Penrose.globalV_metric
#print axioms AdS5CFT4.Perturbative.Penrose.sphereV_metric
