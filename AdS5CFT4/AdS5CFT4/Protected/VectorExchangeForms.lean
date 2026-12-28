import AdS5CFT4.Protected.VectorExchangeFrame
/-! # Actual gauge potential, exterior derivative and Maxwell divergence
The field strength is obtained from the exterior derivative of an explicit
normalizable one-form. Its invariant divergence is formed by tracing the
covariant derivative in the five-dimensional Poincaré orthonormal frame. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.VectorExchange
open Real Filter
def grad (a:P) (p:P) (i:I):=K p a*v p a i
def fgrad (f:P→ℝ) (p:P) (i:I):=p 0*dir f p i
def regular (f:P→ℝ) (p:P) (i:I):=DifferentiableAt ℝ (fun s=>f (seg p i s)) 0

lemma grad_true {p a:P} (hz:0<p 0) (ha:a 0=0) (i:I) :
  fgrad (fun x=>K x a) p i=grad a p i:=by
  unfold fgrad dir;rw [(kD hz ha i).deriv];unfold grad;field_simp [hz.ne']

lemma grad_reg {p a:P} (hz:0<p 0) (ha:a 0=0) (i j:I):
    regular (fun x=>grad a x j) p i:=(kD hz ha i).differentiableAt.mul (vD hz ha i j).differentiableAt

lemma hess {p a:P} (hz:0<p 0) (ha:a 0=0) (i j:I) :
    dcov (grad a) p i j=K p a*(2*v p a i*v p a j-del i j):=by
  have H:=(busemann_hess hz ha i j)
  unfold dcov dir at H ⊢;unfold grad
  rw [show deriv (fun s=>K (seg p i s) a*v (seg p i s) a j) 0=_ from ((kD hz ha i).mul (vD hz ha i j)).deriv];rw [(vD hz ha i j).deriv] at H
  simp only [seg0] at *;field_simp [hz.ne'];linear_combination (K p a)*H

def exterior (f:P→I→ℝ) (p:P) (i j:I):=dcov f p i j-dcov f p j i
def potential (a b:P) (p:P) (j:I):=
  (K p b*grad a p j-K p a*grad b p j)/(4*Q a b)
def wedge (a b:P) (p:P) (i j:I):=
  (grad b p i*grad a p j-grad a p i*grad b p j)/(2*Q a b)

private lemma product (f:P→ℝ) (X:P→I→ℝ) (p:P) (i j:I) (h:regular f p i)
    (g:regular (fun w=>X w j) p i) :
    dcov (fun w n=>f w*X w n) p i j=fgrad f p i*X p j+f p*dcov X p i j:=by
  unfold dcov fgrad dir;rw [show deriv (fun s=>f (seg p i s)*X (seg p i s) j) 0=_ from (h.hasDerivAt.mul g.hasDerivAt).deriv];simp only [seg0];ring

private lemma difference (X Y:P→I→ℝ) (l:ℝ) (p:P) (i j:I) (h:regular (fun w=>X w j) p i)
    (g:regular (fun w=>Y w j) p i) : dcov (fun w n=>(X w n-Y w n)/l) p i j=
    (dcov X p i j-dcov Y p i j)/l:=by
  unfold dcov dir;rw [show deriv (fun s=>(X (seg p i s) j-Y (seg p i s) j)/l) 0=_ from ((h.hasDerivAt.sub g.hasDerivAt).div_const l).deriv];ring

lemma potential_deriv {p a b:P} (hz:0<p 0) (ha:a 0=0) (hb:b 0=0) (i j:I):
    dcov (potential a b) p i j=
    (grad b p i*grad a p j-grad a p i*grad b p j+
     K p b*dcov (grad a) p i j-K p a*dcov (grad b) p i j)/(4*Q a b) := by
  have KA:=fun i=> (kD hz ha i).differentiableAt
  have KB:=fun i=> (kD hz hb i).differentiableAt
  let F:=fun (x y:P) (w:P) (n:I)=>K w y*grad x w n
  change dcov (fun w n=>(F a b w n-F b a w n)/(4*Q a b)) p i j=_
  rw [difference (F a b) (F b a) (4*Q a b) p i j ((KB i).mul (grad_reg hz ha i j)) ((KA i).mul (grad_reg hz hb i j))]
  unfold F;rw [product (fun w=>K w b) (grad a) p i j (KB i) (grad_reg hz ha i j),product (fun w=>K w a) (grad b) p i j (KA i) (grad_reg hz hb i j),
    grad_true hz ha,grad_true hz hb];ring

theorem field_strength {p a b:P} (hz:0<p 0) (ha:a 0=0) (hb:b 0=0) (i j:I):
    exterior (potential a b) p i j=wedge a b p i j:=by
  unfold exterior;rw [potential_deriv hz ha hb,potential_deriv hz ha hb,
    hess hz ha,hess hz hb,hess hz ha,hess hz hb,del_symm j i]
  unfold wedge;ring

/-- Covariant derivative of both lower indices, before taking the trace. -/
def d2 (F:P→I→I→ℝ) (p:P) (k i j:I):=p 0*dir (fun w=>F w i j) p k+
  del i 0*F p k j-del k i*F p 0 j+del j 0*F p i k-del k j*F p i 0
def divergence (F:P→I→I→ℝ) (p:P) (j:I):=∑ k:I,d2 F p k k j

lemma wedgeD {p a b:P} (hz:0<p 0) (ha:a 0=0) (hb:b 0=0) (k i j:I) :
    d2 (wedge a b) p k i j=(dcov (grad b) p k i*grad a p j+grad b p i*dcov (grad a) p k j-
      dcov (grad a) p k i*grad b p j-grad a p i*dcov (grad b) p k j)/(2*Q a b):=by
  have A:=fun n=>(grad_reg hz ha k n).hasDerivAt
  have B:=fun n=>(grad_reg hz hb k n).hasDerivAt
  unfold d2 dir wedge;rw [show deriv (fun s=>(grad b (seg p k s) i*grad a (seg p k s) j-grad a (seg p k s) i*grad b (seg p k s) j)/(2*Q a b)) 0=_ from ((((B i).mul (A j)).sub ((A i).mul (B j))).div_const (2*Q a b)).deriv]
  unfold dcov dir;simp only [seg0];ring

end AdS5CFT4.Protected.Witten.VectorExchange
#print axioms AdS5CFT4.Protected.Witten.VectorExchange.field_strength
#print axioms AdS5CFT4.Protected.Witten.VectorExchange.wedgeD
