import AdS5CFT4.Protected.VectorExchangeMaxwell
/-! # The actual two-boundary-point Busemann frame for the Einstein exchange
Both sum and difference covectors are differentiated in five original AdS
coordinates.  Their orthogonality is derived from the actual Poisson legs,
not a pointwise choice of polarization. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Graviton
open Real Filter VectorExchange
def S (a b p:P):=VectorExchange.K p a*VectorExchange.K p b
def C (a b p:P):=2*Q a b*S a b p
def H (a b p:P):= -S a b p/(3*Q a b)
def N (a b:P) (p:P) (i:I):=v p a i+v p b i
def D (a b:P) (p:P) (i:I):=v p a i-v p b i
lemma hc (a b p:P) (ab:Q a b≠0):H a b p*C a b p= -(2/3:ℝ)*(S a b p)^2:=by unfold H C;field_simp [ab] <;> ring
lemma regS {p a b:P} (hz:0<p 0) (ha:a 0=0) (hb:b 0=0) (k:I):regular (S a b) p k:=(kD hz ha k).differentiableAt.mul (kD hz hb k).differentiableAt
lemma regH {p a b:P} (hz:0<p 0) (ha:a 0=0) (hb:b 0=0) (k:I):regular (H a b) p k:=((regS hz ha hb k).neg).div_const _
lemma regN {p a b:P} (hz:0<p 0) (ha:a 0=0) (hb:b 0=0) (k i:I):regular (fun w=>N a b w i) p k:=(vD hz ha k i).differentiableAt.add (vD hz hb k i).differentiableAt
lemma regD {p a b:P} (hz:0<p 0) (ha:a 0=0) (hb:b 0=0) (k i:I):regular (fun w=>D a b w i) p k:=(vD hz ha k i).differentiableAt.sub (vD hz hb k i).differentiableAt
lemma dH {p a b:P} (hz:0<p 0) (ha:a 0=0) (hb:b 0=0) (k:I):fgrad (H a b) p k=H a b p*N a b p k:=by
  have E:=((((kD hz ha k).mul (kD hz hb k)).neg).div_const (3*Q a b)).deriv
  simp only [Pi.neg_apply,Pi.mul_apply] at E;unfold fgrad dir H S;rw [E]
  simp only [seg0];unfold N;field_simp [hz.ne'] <;> ring
lemma dC {p a b:P} (hz:0<p 0) (ha:a 0=0) (hb:b 0=0) (k:I):fgrad (C a b) p k=C a b p*N a b p k:=by
  have E:=(((kD hz ha k).mul (kD hz hb k)).const_mul (2*Q a b)).deriv
  simp only [Pi.mul_apply] at E;unfold fgrad dir C S;rw [E]
  simp only [seg0];unfold N;field_simp [hz.ne'] <;> ring
lemma dN {p a b:P} (hz:0<p 0) (ha:a 0=0) (hb:b 0=0) (k i:I):
    dcov (N a b) p k i=(N a b p k*N a b p i+D a b p k*D a b p i)/2-2*del k i:=by
  have A:=busemann_hess hz ha k i;have B:=busemann_hess hz hb k i
  have E:=((vD hz ha k i).add (vD hz hb k i)).deriv
  change deriv (fun s=>v (seg p k s) a i+v (seg p k s) b i) 0=_ at E
  unfold dcov dir N D at *;rw [E];rw [(vD hz ha k i).deriv] at A;rw [(vD hz hb k i).deriv] at B
  linear_combination A+B
lemma dD {p a b:P} (hz:0<p 0) (ha:a 0=0) (hb:b 0=0) (k i:I):
    dcov (D a b) p k i=(N a b p k*D a b p i+D a b p k*N a b p i)/2:=by
  have A:=busemann_hess hz ha k i;have B:=busemann_hess hz hb k i
  have E:=((vD hz ha k i).sub (vD hz hb k i)).deriv
  change deriv (fun s=>v (seg p k s) a i-v (seg p k s) b i) 0=_ at E
  unfold dcov dir N D at *;rw [E];rw [(vD hz ha k i).deriv] at A;rw [(vD hz hb k i).deriv] at B
  linear_combination A-B
lemma dot_comm (x y:P):inner5 x y=inner5 y x:=by unfold inner5;apply Finset.sum_congr rfl;intro;intro;ring
lemma NN {p a b:P} (hz:0<p 0) (ha:a 0=0) (hb:b 0=0):inner5 (N a b p) (N a b p)=4-2*C a b p:=by
  have Q:=gradient_dot hz ha hb;have A:=gradient_unit hz ha;have B:=gradient_unit hz hb;have W:=dot_comm (v p b) (v p a)
  unfold N inner5 C S at *;simp only [mul_add,add_mul,Finset.sum_add_distrib];linarith only [Q,A,B,W]
lemma DD {p a b:P} (hz:0<p 0) (ha:a 0=0) (hb:b 0=0):inner5 (D a b p) (D a b p)=2*C a b p:=by
  have Q:=gradient_dot hz ha hb;have A:=gradient_unit hz ha;have B:=gradient_unit hz hb;have W:=dot_comm (v p b) (v p a)
  unfold D inner5 C S at *;simp only [mul_sub,sub_mul,Finset.sum_sub_distrib];linarith only [Q,A,B,W]
lemma ND {p a b:P} (hz:0<p 0) (ha:a 0=0) (hb:b 0=0):inner5 (N a b p) (D a b p)=0:=by
  have A:=gradient_unit hz ha;have B:=gradient_unit hz hb;have W:=dot_comm (v p b) (v p a)
  unfold N D inner5 at *;simp only [mul_sub,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib];linarith only [A,B,W]
end AdS5CFT4.Protected.Witten.Graviton
#print axioms AdS5CFT4.Protected.Witten.Graviton.dD
#print axioms AdS5CFT4.Protected.Witten.Graviton.ND
