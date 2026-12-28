import AdS5CFT4.Moduli.D3Harmonic

/-! Full warped D3 metric in ten Cartesian coordinates, not just its
throat. Work with A=(log H)/4; the two warp factors are exp(∓2A).
The only input here is the value and first derivative of A. -/
noncomputable section
namespace AdS5CFT4.Moduli.Warp
open Real BigOperators
inductive Ix | p (i:Fin 4) | t (a:Fin 6) deriving DecidableEq
open Ix
def tot (f:Ix→ℝ):ℝ := (∑i,f (p i)) + ∑a,f (t a)
def η (i:Fin 4):ℝ := if i=0 then -1 else 1
def ηm (i j:Fin 4):ℝ := if i=j then η i else 0
def kd {n:ℕ} (i j:Fin n):ℝ := if i=j then 1 else 0
def metric (A:ℝ):Ix→Ix→ℝ
  | p i,p j => exp (-2*A)*ηm i j
  | t a,t b => exp (2*A)*kd a b
  | _,_ => 0
def invMetric (A:ℝ):Ix→Ix→ℝ
  | p i,p j => exp (2*A)*ηm i j
  | t a,t b => exp (-2*A)*kd a b
  | _,_ => 0
theorem sign_sq (i:Fin 4):η i*η i=1 := by simp [η]; split_ifs <;> norm_num
theorem exp_inv (A:ℝ) : exp (2*A)*exp (-2*A)=1 := by rw [←exp_add]; ring_nf; exact exp_zero
theorem metric_inverse (A:ℝ) (k l:Ix) :
    tot (fun i↦invMetric A k i*metric A i l)=if k=l then 1 else 0 := by
  cases k <;> cases l <;> simp [tot,invMetric,metric,ηm,kd,mul_ite,ite_mul]
  all_goals split_ifs <;> simp_all [mul_assoc,mul_left_comm,mul_comm,sign_sq,exp_inv]
  all_goals rw [←exp_add]; ring_nf; simp

def metricJet (A:ℝ) (d:Fin 6→ℝ):Ix→Ix→Ix→ℝ
  | t a,p i,p j => -2*d a*(exp (-2*A)*ηm i j)
  | t a,t b,t c => 2*d a*(exp (2*A)*kd b c)
  | _,_,_ => 0

def coordD (i:Ix) (f:D3Transverse→ℝ) (y:D3Transverse) : ℝ :=
  match i with | p _ => 0 | t a => cartesianPartial f a y

theorem genuine_metric_jet {A:D3Transverse→ℝ} {y:D3Transverse} {d:Fin 6→ℝ}
    (da:∀a,HasDerivAt (fun s:ℝ↦A (y+s • transverseAxis a)) (d a) 0) (k i j:Ix) :
    coordD k (fun z↦metric (A z) i j) y=metricJet (A y) d k i j := by
  cases k with
  | p _ => rfl
  | t a =>
    cases i <;> cases j <;> simp only [coordD,cartesianPartial,metric,metricJet]
    · convert ((((da a).const_mul (-2)).exp).mul_const _).deriv using 1 <;> simp <;> ring
    · simp
    · simp
    · convert ((((da a).const_mul 2).exp).mul_const _).deriv using 1 <;> simp <;> ring

def connection (A:D3Transverse→ℝ) (y:D3Transverse) (k a b:Ix):ℝ :=
  tot fun l↦invMetric (A y) k l/2*(coordD a (fun z↦metric (A z) l b) y+
      coordD b (fun z↦metric (A z) l a) y-coordD l (fun z↦metric (A z) a b) y)

def Γ (h:ℝ) (d:Fin 6→ℝ):Ix→Ix→Ix→ℝ
  | p i,p j,t a | p i,t a,p j => -kd i j*d a
  | t a,p i,p j => h*ηm i j*d a
  | t a,t b,t c => kd a b*d c+kd a c*d b-kd b c*d a
  | _,_,_ => 0

def diagI (A:ℝ):Ix→ℝ
  | p i => exp (2*A)*η i
  | t _ => exp (-2*A)
theorem row_inverse (A:ℝ) (k j:Ix):invMetric A k j=if k=j then diagI A k else 0 := by
  cases k <;> cases j <;> simp [invMetric,diagI,ηm,kd,mul_ite]
theorem tot_pick (k:Ix) (c:ℝ) (f:Ix→ℝ) :
    tot (fun j↦(if k=j then c else 0)/2*f j)=c/2*f k := by
  cases k <;> simp [tot,ite_div,ite_mul]
theorem connection_components {A:D3Transverse→ℝ} {y:D3Transverse} {d:Fin 6→ℝ}
    (da:∀a,HasDerivAt (fun s:ℝ↦A (y+s • transverseAxis a)) (d a) 0) (k i j:Ix) :
    connection A y k i j=Γ (exp (-4*A y)) d k i j := by
  have en(a:ℝ):exp (-2*a)=(exp (2*a))⁻¹ := by rw [show -2*a= -(2*a) by ring,Real.exp_neg]
  have en4(a:ℝ):exp (-4*a)=(exp (2*a)*exp (2*a))⁻¹ := by
    rw [show -4*a= -(2*a+2*a) by ring,Real.exp_neg,Real.exp_add]
  unfold connection; simp only [row_inverse,genuine_metric_jet da]
  rw [tot_pick]
  cases k <;> cases i <;> cases j <;> simp only [diagI,metricJet,Γ,ηm,kd,en,en4,η]
  all_goals repeat' split_ifs at *
  all_goals subst_vars
  all_goals simp_all
  all_goals field_simp <;> ring

#print axioms metric_inverse
#print axioms connection_components
end AdS5CFT4.Moduli.Warp
