import AdS5CFT4.Protected.RCurrentFreeScalar
/-! Actual single-contraction dimension-two channel of two Cartan
currents of the free canonical scalar sector. The current is the
unit-plane rotation, at finite adjoint dimension d; derivative-
derivative contraction leaves the undifferentiated pair. The
singlet bilinear and the genuine diagonal traceless 20' are
separated below. No nonrenormalization input is made. -/
noncomputable section
namespace AdS5CFT4.Gauge.RCurrent20OPE
open Real Finset
open AdS5CFT4.Protected.Witten
open AdS5CFT4.Protected.Witten.RCurrent
open AdS5CFT4.Protected.Witten.MaxwellSource
open scoped BigOperators

abbrev Flav:=Fin 3
abbrev Plane:=Fin 2
abbrev Field(d:ℕ):=Flav→Fin d→Plane→ℝ

def eps (a b:Plane):ℝ:=if a=0 ∧ b=1 then 1 else if a=1 ∧ b=0 then -1 else 0
def singleWick {d:ℕ}(i j:Flav)(φ ψ:Field d)(x:E4)(μ ν:Idx):ℝ:=
  ∑a:Fin d,∑b:Fin d,∑u:Plane,∑v:Plane,∑w:Plane,∑t:Plane,
    eps u v*eps w t*(φ i a u)*(ψ j b w)*
       (if i=j ∧ a=b ∧ v=t then -diff (fun X=>diff G X μ) x ν else 0)

def bilinear {d:ℕ}(φ ψ:Field d)(i:Flav):ℝ:=
  ∑a:Fin d,∑u:Plane,φ i a u*ψ i a u

/-- Actual color and flavor Kronecker contractions of the two
derivative fields, for arbitrary independent endpoints φ and ψ. -/
theorem true_wick {d:ℕ}(i j:Flav)(φ ψ:Field d)(x:E4)(μ ν:Idx):
    singleWick i j φ ψ x μ ν=
      if i=j then -diff (fun X=>diff G X μ) x ν*bilinear φ ψ i else 0:=by
  by_cases h:i=j
  · subst j
    simp [singleWick,bilinear,eps,Fin.sum_univ_two,mul_ite,ite_mul]
    rw [Finset.mul_sum,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq,Finset.sum_ite_eq'] <;>ring
  · simp [singleWick,h]

/-- Actual separated dimension-two coefficient, with unit canonical
G(x)=1/(4π²|x|²), i.e. one factor of the physical Laplace Green. -/
theorem actual_ope_kernel {d:ℕ}(i:Flav)(φ:Field d){x:E4}(hx:x≠0)(μ ν:Idx):
    singleWick i i φ φ x μ ν=
      (2*Cφ*eta μ ν/‖x‖^4-8*Cφ*x μ*x ν/‖x‖^6)*bilinear φ φ i:=by
  rw [true_wick,if_pos rfl,true_hess hx]
  ring

def mean {d:ℕ}(φ:Field d):ℝ:=(∑i:Flav,bilinear φ φ i)/3
def primary20 {d:ℕ}(φ:Field d)(i:Flav):ℝ:=bilinear φ φ i-mean φ

theorem tracefree {d:ℕ}(φ:Field d): ∑i:Flav,primary20 φ i=0:=by
  unfold primary20 mean
  norm_num [Fin.sum_univ_three]
  ring

theorem actual_projection {d:ℕ}(φ:Field d)(i:Flav){x:E4}(hx:x≠0)(μ ν:Idx):
    singleWick i i φ φ x μ ν=
      (2*Cφ*eta μ ν/‖x‖^4-8*Cφ*x μ*x ν/‖x‖^6)*(primary20 φ i+mean φ):=by
  rw [actual_ope_kernel i φ hx]
  unfold primary20
  ring

#print axioms true_wick
#print axioms actual_ope_kernel
#print axioms actual_projection
end AdS5CFT4.Gauge.RCurrent20OPE
