import AdS5CFT4.Localization.InstantonRectangleGrid
/-! # The actual conditional rectangle SU(2) upper-pole sum
Source 2102.09537 equations (3.17)--(3.20). The two upper
poles are at a_j+i; the factor i from dz/(2π) is included
in the readout. Here the all-Young reduction is explicitly
an input; the rational residues are independently evaluated.
-/
noncomputable section
open Complex Real
namespace AdS5CFT4.Localization.InstantonRectangle

def edge(p q v:ℂ):ℂ:=
  (v+Complex.I*(p-1))*(v+Complex.I*(q-1))/((v-Complex.I)*(v+Complex.I*(p+q-1)))
def simple(p q v:ℂ):ℂ:=1/((v-Complex.I)*(v+Complex.I*(p+q-1))^2)
def removed(p q v:ℂ):ℂ:=
  (v+Complex.I*(p-1))*(v+Complex.I*(q-1))/(v+Complex.I*(p+q-1))
def simpleRemoved(p q v:ℂ):ℂ:=1/(v+Complex.I*(p+q-1))^2
def coeff(p q:ℂ):ℂ:=2/p^2+2/q^2
def corr(p q:ℂ):ℂ:=(p+q)*(q-p)^2/(p*q)
def upperIntegrand(p q v w:ℂ):ℂ:=
  coeff p q*edge p q v*edge p q w+
  Complex.I*corr p q*(simple p q v*edge p q w+edge p q v*simple p q w)
def localRemoved(p q v w:ℂ):ℂ:=
  coeff p q*removed p q v*edge p q w+
  Complex.I*corr p q*(simpleRemoved p q v*edge p q w+removed p q v*simple p q w)
def residueReadout(p q d:ℂ):ℂ:=Complex.I*localRemoved p q Complex.I (d+Complex.I)

theorem edge_factor(v:ℂ)(p q:ℕ):edgeFactor v p q=edge p q v:=by
  unfold edgeFactor edge shift
  push_cast
  ring
theorem edge_cancel(p q v:ℂ)(H:v≠Complex.I):
    (v-Complex.I)*edge p q v=removed p q v:=by
  unfold edge removed
  by_cases D:v+Complex.I*(p+q-1)=0
  · simp [D]
  field_simp [sub_ne_zero.mpr H,D]
theorem simple_cancel(p q v:ℂ)(H:v≠Complex.I):
    (v-Complex.I)*simple p q v=simpleRemoved p q v:=by
  unfold simple simpleRemoved
  by_cases D:v+Complex.I*(p+q-1)=0
  · simp [D]
  field_simp [sub_ne_zero.mpr H,D]
theorem actual_local_cancel(p q v w:ℂ)(H:v≠Complex.I):
    (v-Complex.I)*upperIntegrand p q v w=localRemoved p q v w:=by
  unfold upperIntegrand localRemoved
  calc
    _=coeff p q*((v-Complex.I)*edge p q v)*edge p q w+
      Complex.I*corr p q*(((v-Complex.I)*simple p q v)*edge p q w+
      ((v-Complex.I)*edge p q v)*simple p q w):=by ring
    _=_:=by rw [edge_cancel _ _ _ H,simple_cancel _ _ _ H]

theorem removed_I(p q:ℂ)(S:p+q≠0):
    removed p q Complex.I=Complex.I*p*q/(p+q):=by
  unfold removed
  have E:Complex.I+Complex.I*(p-1)=Complex.I*p:=by ring
  have F:Complex.I+Complex.I*(q-1)=Complex.I*q:=by ring
  have H:Complex.I+Complex.I*(p+q-1)=Complex.I*(p+q):=by ring
  rw [E,F,H]
  field_simp [Complex.I_ne_zero,S]
theorem simpleRemoved_I(p q:ℂ)(S:p+q≠0):
    simpleRemoved p q Complex.I= -1/(p+q)^2:=by
  unfold simpleRemoved
  rw [show Complex.I+Complex.I*(p+q-1)=Complex.I*(p+q) by ring,mul_pow,Complex.I_sq,neg_one_mul]
  simp [one_div,inv_neg,neg_div]

theorem residue_readout(p q d:ℂ)(P:p≠0)(Q:q≠0)(S:p+q≠0):
    residueReadout p q d=-(p+q)/(p*q)*edge p q (d+Complex.I)
      -Complex.I*(p-q)^2*simple p q (d+Complex.I):=by
  unfold residueReadout localRemoved
  rw [removed_I p q S,simpleRemoved_I p q S]
  unfold coeff corr
  field_simp [P,Q,S]
  ring_nf
  norm_num [Complex.I_sq]
  ring

theorem edge_at_shift(p q d:ℂ)(D:d≠0)(S:d+Complex.I*(p+q)≠0):
    edge p q (d+Complex.I)=1-p*q/(d*(d+Complex.I*(p+q))):=by
  unfold edge
  rw [show d+Complex.I+Complex.I*(p-1)=d+Complex.I*p by ring,
    show d+Complex.I+Complex.I*(q-1)=d+Complex.I*q by ring,
    show d+Complex.I-Complex.I=d by ring,
    show d+Complex.I+Complex.I*(p+q-1)=d+Complex.I*(p+q) by ring]
  field_simp [D,S]
  ring_nf
  norm_num [Complex.I_sq]
  ring
theorem simple_at_shift(p q d:ℂ):
    simple p q (d+Complex.I)=1/(d*(d+Complex.I*(p+q))^2):=by
  unfold simple
  rw [show d+Complex.I-Complex.I=d by ring,
    show d+Complex.I+Complex.I*(p+q-1)=d+Complex.I*(p+q) by ring]

theorem pair_den(p s:ℝ)(D:p≠0):
    (p:ℂ)≠0 ∧ (p:ℂ)+Complex.I*(s:ℂ)≠0 ∧ -(p:ℂ)+Complex.I*(s:ℂ)≠0 ∧
      ((p:ℂ)^2+(s:ℂ)^2)≠0:=by
  have A:(p:ℂ)≠0:=by exact_mod_cast D
  refine ⟨A,?_,?_,?_⟩
  · intro E;have H:=congrArg Complex.re E;simp at H;exact D H
  · intro E;have H:=congrArg Complex.re E;simp at H;exact D H
  · exact_mod_cast (show p^2+s^2≠0 from (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero D) (sq_nonneg s)).ne')

theorem reciprocal_pair(d s:ℝ)(H:d≠0):
    1/((d:ℂ)*((d:ℂ)+Complex.I*(s:ℂ)))+
      1/(-(d:ℂ)*(-(d:ℂ)+Complex.I*(s:ℂ)))=2/((d:ℂ)^2+(s:ℂ)^2):=by
  obtain ⟨A,B,C,D⟩:=pair_den d s H
  field_simp [A,B,C,D]
  ring_nf
  norm_num [Complex.I_sq]
theorem simple_pair(d s:ℝ)(H:d≠0):
    1/((d:ℂ)*((d:ℂ)+Complex.I*(s:ℂ))^2)+
      1/(-(d:ℂ)*(-(d:ℂ)+Complex.I*(s:ℂ))^2)= -4*Complex.I*(s:ℂ)/((d:ℂ)^2+(s:ℂ)^2)^2:=by
  obtain ⟨A,B,C,D⟩:=pair_den d s H
  field_simp [A,B,C,D]
  ring_nf
  norm_num [Complex.I_sq,pow_succ]
  ring

def regular(p q d:ℝ):ℝ:=
  -2*(p+q)/(p*q)+2*(p+q)/(d^2+(p+q)^2)-4*(p+q)*(p-q)^2/(d^2+(p+q)^2)^2

theorem two_upper_residues(p q d:ℝ)(P:0 < p)(Q:0 < q)(D:d≠0):
    residueReadout p q d+residueReadout p q (-(d:ℂ))=(regular p q d:ℂ):=by
  have P':(p:ℂ)≠0:=by exact_mod_cast P.ne'
  have Q':(q:ℂ)≠0:=by exact_mod_cast Q.ne'
  have S':(p:ℂ)+(q:ℂ)≠0:=by exact_mod_cast (add_pos P Q).ne'
  obtain ⟨A,B,C,E⟩:=pair_den d (p+q) D
  push_cast at B C E
  rw [residue_readout _ _ _ P' Q' S',residue_readout _ _ _ P' Q' S',
    edge_at_shift _ _ _ A B,edge_at_shift _ _ _ (neg_ne_zero.mpr A) C,
    simple_at_shift,simple_at_shift]
  have F:((1:ℂ)/((d:ℂ)*((d:ℂ)+Complex.I*((p:ℂ)+q))))+
      1/(-(d:ℂ)*(-(d:ℂ)+Complex.I*((p:ℂ)+q)))=2/((d:ℂ)^2+((p:ℂ)+q)^2):=by
    exact_mod_cast reciprocal_pair d (p+q) D
  have G:((1:ℂ)/((d:ℂ)*((d:ℂ)+Complex.I*((p:ℂ)+q))^2))+
      1/(-(d:ℂ)*(-(d:ℂ)+Complex.I*((p:ℂ)+q))^2)= -4*Complex.I*((p:ℂ)+q)/((d:ℂ)^2+((p:ℂ)+q)^2)^2:=by
    exact_mod_cast simple_pair d (p+q) D
  unfold regular
  push_cast
  calc
    _=-(p+q:ℂ)/(p*q)*(2-p*q*(1/((d:ℂ)*((d:ℂ)+Complex.I*(p+q)))+
      1/(-(d:ℂ)*(-(d:ℂ)+Complex.I*(p+q)))))-
      Complex.I*(p-q)^2*(1/((d:ℂ)*((d:ℂ)+Complex.I*(p+q))^2)+
      1/(-(d:ℂ)*(-(d:ℂ)+Complex.I*(p+q))^2)):=by ring
    _=_:=by rw [F,G];field_simp [P',Q',E];ring_nf;norm_num [Complex.I_sq];ring

theorem source_eq_320(p q d:ℝ)(P:0 < p)(Q:0 < q):
    regular p q d= -(2/p+2/q)*(d^4+(2*p^2+3*p*q+2*q^2)*d^2+
      5*(p^3*q+p*q^3)+p^4+q^4)/(d^2+(p+q)^2)^2:=by
  unfold regular
  have S:0 < d^2+(p+q)^2:=by positivity
  field_simp [P.ne',Q.ne',S.ne']
  ring

#print axioms actual_local_cancel
#print axioms two_upper_residues
#print axioms source_eq_320
end AdS5CFT4.Localization.InstantonRectangle
