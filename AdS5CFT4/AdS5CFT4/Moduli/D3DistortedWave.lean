import AdS5CFT4.Moduli.D3GlobalOutgoing
import AdS5CFT4.Moduli.D3FreeJostWave

/-! Reconstruct the actual full-H radial wave from its asymptotic
transport. The inverse-radius carrier phases recombine into the
Schrödinger equation with the complete D3 potential and the
six-dimensional centrifugal coefficient 15/4. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Outer
open Complex Real Set Filter
open scoped Topology
def z(a x:ℝ):V2:=full a (1/x)
def Dpot(a x:ℝ):ℝ:=a^4/x^4-15/(4*x^2)
def AA(a x:ℝ)(q:V2):V2:=
  ((I/2)*(Dpot a x:ℂ)*(q.1+osc (-2*x)*q.2),
  (-I/2)*(Dpot a x:ℂ)*(osc (2*x)*q.1+q.2))
theorem zjet(a:ℝ){x:ℝ}(hx:0<x):HasDerivAt (z a) (AA a x (z a x)) x:=by
  have inv:HasDerivAt (fun x:ℝ↦1/x) (-1/x^2) x:=by
    simpa [one_div,div_eq_mul_inv,Pi.inv_def] using (hasDerivAt_id x).inv hx.ne'
  have th:=(full_jet a (s:=1/x) (by positivity)).scomp x inv
  apply th.congr_deriv
  change (-1/x^2) • G a 1 (1/x) (z a x) = AA a x (z a x)
  have idp:(-1/x^2)*Q a 1 (1/x)= -Dpot a x:=by unfold Q Dpot; field_simp <;> ring
  have pr:(2:ℝ)/(1*(1/x))=2*x:=by field_simp
  have nr:(-2:ℝ)/(1*(1/x))= -2*x:=by field_simp
  have co: ((-1/x^2:ℝ):ℂ)*(Q a 1 (1/x):ℂ) = -(Dpot a x:ℂ) :=by exact_mod_cast idp
  have dc:(Dpot a x:ℂ)= - (((-1/x^2:ℝ):ℂ)*(Q a 1 (1/x):ℂ)):=by linear_combination co
  ext <;> simp only [AA,G,Prod.smul_fst,Prod.smul_snd,Complex.real_smul,nr,pr,dc] <;>ring

def phys(x:ℝ)(q:V2):ℂ:=osc x*q.1+osc (-x)*q.2
def momentum(x:ℝ)(q:V2):ℂ:=I*(osc x*q.1-osc (-x)*q.2)
theorem osc_add(x y:ℝ):osc (x+y)=osc x*osc y:=by simp [osc,mul_add,Complex.exp_add]
theorem osc_der(x:ℝ):HasDerivAt osc (I*osc x) x:=Jost.phase_deriv x
theorem osc_neg_der(x:ℝ):HasDerivAt (fun y↦osc (-y)) (-I*osc (-x)) x :=by
  have e:=(osc_der (-x)).scomp x (hasDerivAt_id x).fun_neg
  convert e using 1 <;>simp [Function.comp_def,Complex.real_smul]
theorem residual_phases (a x:ℝ)(q:V2):
    phys x (AA a x q)=0 ∧ momentum x (AA a x q)= -(Dpot a x:ℂ)*phys x q :=by
  have p:osc x*osc (-2*x)=osc (-x):=by rw [←osc_add];congr 1;ring
  have m:osc (-x)*osc (2*x)=osc x:=by rw [←osc_add];congr 1;ring
  constructor
  · unfold phys AA;dsimp
    linear_combination (norm:=ring_nf) (I/2)*(Dpot a x:ℂ)*q.2*p-
      (I/2)*(Dpot a x:ℂ)*q.1*m
  · unfold phys momentum AA;dsimp
    linear_combination (norm:=ring_nf) I*(I/2)*(Dpot a x:ℂ)*q.2*p+
      I*(I/2)*(Dpot a x:ℂ)*q.1*m+
      ((Dpot a x:ℂ)*(osc x*q.1+osc (-x)*q.2))*Complex.I_sq

theorem schrodinger (a:ℝ){x:ℝ}(hx:0<x):
    HasDerivAt (fun s↦phys s (z a s)) (momentum x (z a x)) x ∧
    HasDerivAt (fun s↦momentum s (z a s)) (-((1:ℂ)+(Dpot a x:ℂ))*phys x (z a x)) x :=by
  have d:=zjet a hx
  have u:=(osc_der x).fun_mul d.fst
  have v:=(osc_neg_der x).fun_mul d.snd
  have g:=residual_phases a x (z a x)
  constructor
  · apply (u.fun_add v).congr_deriv
    unfold phys at g;unfold momentum;linear_combination (norm:=ring_nf) g.1
  · apply ((u.fun_sub v).const_mul I).congr_deriv
    obtain ⟨_,g⟩:=g;unfold momentum phys at g;unfold phys
    linear_combination (norm:=ring_nf) g+(osc x*(z a x).1+osc (-x)*(z a x).2)*Complex.I_sq

#print axioms schrodinger
end AdS5CFT4.Moduli.Absorb.Outer
