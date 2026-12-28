import AdS5CFT4.Perturbative.GiantMagnonProfile

/-! # Actual D3 target metric, constrained string, and equatorial Noether charge

The embedding rotates a Cartesian sphere vector; its two true partial
derivatives are evaluated in that rotating frame. Thus the Virasoro
constraints and the defect in angular-momentum density are obtained from
the target metric rather than used to posit a magnon dispersion law. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantMagnon
open Real Penrose CircularString
open scoped BigOperators
set_option linter.unusedSimpArgs false

def aaxis : Four:=![1,0,0,0]
def baxis : Four:=![0,1,0,0]
def daxis : Four:=![0,0,1,0]
def n (c s t σ : ℝ) (i : Fin 4):=mode (aaxis i) (baxis i) (daxis i) c s t σ
def nt (c s t σ : ℝ) (i : Fin 4):=deriv (fun x=>n c s x σ i) t
def ns (c s t σ : ℝ) (i : Fin 4):=deriv (fun x=>n c s t x i) σ
def rot (t p q r : ℝ) : Four:=![cos t*p-sin t*q,sin t*p+cos t*q,r,0]
def angular (x v : Four) :=x 0*v 1-x 1*v 0

theorem cartesian (c s t σ : ℝ) : n c s t σ=rot t c (s*w (rapid c s t σ)) (s*h (rapid c s t σ)):=by
  funext i;fin_cases i <;>simp [n,mode,x,A,B,aaxis,baxis,daxis,rot] <;>ring

theorem tangents {s : ℝ} (S : 0<s) (c t σ : ℝ) :
    let u:=rapid c s t σ;
    nt c s t σ=rot t (-s*w u) (c-c*h u^2) (c*h u*w u) ∧
    ns c s t σ=rot t 0 (h u^2) (-h u*w u):=by
  dsimp only
  constructor
  · funext i;change deriv (fun z=>mode (aaxis i) (baxis i) (daxis i) c s z σ) t=_
    rw [(tau_jet _ _ _ _ _ _ _).deriv]
    fin_cases i <;>simp [v,A,B,aaxis,baxis,daxis,rot] <;>field_simp [S.ne'] <;>ring
  · funext i;change deriv (fun z=>mode (aaxis i) (baxis i) (daxis i) c s t z) σ=_
    rw [(sigma_jet _ _ _ _ _ _ _).deriv]
    fin_cases i <;>simp [v,A,B,aaxis,baxis,daxis,rot] <;>field_simp [S.ne'] <;>ring

theorem frame (t p q r P Q R : ℝ) :
    d4 (rot t p q r) (rot t P Q R)=p*P+q*Q+r*R ∧
    angular (rot t p q r) (rot t P Q R)=p*Q-q*P:=by
  simp [d4,rot,angular,Fin.sum_univ_four]
  constructor
  · linear_combination (p*P+q*Q)*(Real.sin_sq_add_cos_sq t)
  · linear_combination (p*Q-q*P)*(Real.sin_sq_add_cos_sq t)

theorem metric_charge {c s : ℝ} (S : 0<s) (U : c^2+s^2=1) (t σ : ℝ) :
    let u:=rapid c s t σ
    let X:=n c s t σ;let V:=nt c s t σ;let W:=ns c s t σ
    d4 X X=1 ∧ d4 W W=h u^2 ∧ d4 V V=1-h u^2 ∧ d4 V W=0 ∧ angular X V=1-h u^2:=by
  dsimp only;obtain ⟨T,L⟩:=tangents S c t σ
  rw [cartesian,T,L];simp only [fun a b c d e f g=>(frame a b c d e f g).1,
    fun a b c d e f g=>(frame a b c d e f g).2]
  have W : w (rapid c s t σ)^2=1-h (rapid c s t σ)^2:=by linarith [hw_unit (rapid c s t σ)]
  have C : c^2=1-s^2:=by linarith
  refine ⟨?_,?_,?_,?_,?_⟩ <;> (ring_nf;first |(rw [W,C];ring)| (rw [W];ring)|ring)

theorem constraints {c s : ℝ} (S : 0<s) (U : c^2+s^2=1) (t σ : ℝ) :
    let X:=sixEucl 0 0 (n c s t σ);let V:=sixEucl 0 0 (nt c s t σ);let W:=sixEucl 0 0 (ns c s t σ);
    inner ℝ X X=1 ∧ inner ℝ V W=0 ∧
    amb (centerV 1 t 1) (centerV 1 t 1)+inner ℝ V V+inner ℝ W W=0 ∧
    ∀i,deriv (deriv (fun z=>n c s z σ i)) t-deriv (deriv (fun z=>n c s t z i)) σ=
      -(inner ℝ V V-inner ℝ W W)*n c s t σ i:=by
  obtain ⟨N,V,W,C,_⟩:=metric_charge S U t σ
  simp only [sixEucl_pair,zero_mul,zero_add,center_induced,N,V,W,C,one_pow,one_mul,neg_mul,sub_self]
  refine ⟨trivial,trivial,by ring,?_⟩;intro i
  have E:=sphere_wave S U (aaxis i) (baxis i) (daxis i) t σ
  rw [show 1-h (rapid c s t σ)^2-h (rapid c s t σ)^2=1-2*h (rapid c s t σ)^2 by ring];simpa only [n,neg_mul] using E

end AdS5CFT4.Perturbative.GiantMagnon
#print axioms AdS5CFT4.Perturbative.GiantMagnon.constraints
