import AdS5CFT4.Moduli.D3MagneticVectorSources
/-! True nonaligned flux stress and form contractions. Same
linearized ten-dimensional IIB propagator inputs as the prior
one-plane case; derive the attraction square from the actual
off-diagonal DBI metric sources, not from a rotation of both
flux planes into one common direction. -/
noncomputable section
namespace AdS5CFT4.Moduli.MagneticPair.Vector
open Real Matrix Finset
open AdS5CFT4.Moduli.D3BornInfeld (Vec dot cross D)
open scoped Matrix BigOperators

def stressTensor(b:Vec):Matrix I10 I10 ℝ
  | Sum.inl i,Sum.inl j => vStress 1 b i j
  | _,_ => 0

def stressTrace(b:Vec):ℝ:=∑i:I10,sign10 i*stressTensor b i i
def stressPair(b c:Vec):ℝ:=∑i:I10,∑j:I10,sign10 i*sign10 j*stressTensor b i j*stressTensor c i j

theorem sq_from_mass(b:Vec):D3BornInfeld.sq b=vNorm b^2-1:=by rw [vNorm_sq];unfold D;ring

theorem actual_vector_trace(b:Vec):stressTrace b= -2*(vNorm b+1/vNorm b):=by
  norm_num [stressTrace,stressTensor,sign10,vStress,Fintype.sum_sum_type,Fin.sum_univ_four]
  have H:=sq_from_mass b
  unfold D3BornInfeld.sq dot at H
  field_simp [(vNorm_pos b).ne']
  nlinarith

theorem actual_vector_pair(b c:Vec):
    stressPair b c=vNorm b*vNorm c+
      (3+D3BornInfeld.sq b+D3BornInfeld.sq c+(dot b c)^2)/(vNorm b*vNorm c):=by
  norm_num [stressPair,stressTensor,sign10,vStress,Fintype.sum_sum_type,Fin.sum_univ_four,D3BornInfeld.sq,dot]
  field_simp [(vNorm_pos b).ne',(vNorm_pos c).ne']
  <;>ring

def vNSPair(b c:Vec):ℝ:=dot b c/(vNorm b*vNorm c)
def vRRPair(b c:Vec):ℝ:=dot b c

theorem literal_NS_component_pair(b c:Vec):
    (∑i:Fin 3,(-dot b (fun j=>if i=j then 1 else 0)/vNorm b)*
                (-dot c (fun j=>if i=j then 1 else 0)/vNorm c))=vNSPair b c:=by
  norm_num [vNSPair,dot,Fin.sum_univ_three]
  ring

def exchangeCoeff(b c:Vec):ℝ:=
    stressPair b c-stressTrace b*stressTrace c/8+
      2*vDilatonSource 1 b*vDilatonSource 1 c+2*vNSPair b c-2-2*vRRPair b c

theorem actual_vector_exchange_square(b c:Vec):
    exchangeCoeff b c=(vNorm b*vNorm c-(1+dot b c))^2/(vNorm b*vNorm c):=by
  unfold exchangeCoeff vDilatonSource vNSPair vRRPair
  rw [actual_vector_pair,actual_vector_trace,actual_vector_trace]
  rw [sq_from_mass b,sq_from_mass c]
  field_simp [(vNorm_pos b).ne',(vNorm_pos c).ne']
  <;>ring

theorem vector_angle_identity(b c:Vec):
    (vNorm b*vNorm c)^2-(1+dot b c)^2=D3BornInfeld.sq (b-c)+D3BornInfeld.sq (cross b c):=by
  rw [mul_pow,vNorm_sq,vNorm_sq,D3BornInfeld.cross_identity]
  simp [D,D3BornInfeld.sq,dot,Pi.sub_apply]
  ring

theorem vector_no_force_iff(b c:Vec):exchangeCoeff b c=0 ↔ b=c:=by
  rw [actual_vector_exchange_square]
  constructor
  · intro H
    have Z:(vNorm b*vNorm c-(1+dot b c))^2=0:=
      (div_eq_zero_iff.mp H).resolve_right (mul_ne_zero (vNorm_pos b).ne' (vNorm_pos c).ne')
    have V:vNorm b*vNorm c=1+dot b c:=sub_eq_zero.mp (sq_eq_zero_iff.mp Z)
    have I:=vector_angle_identity b c
    rw [V,sub_self] at I
    have B:D3BornInfeld.sq (b-c)=0:=by linarith [D3BornInfeld.sq_nonnegative (b-c),D3BornInfeld.sq_nonnegative (cross b c)]
    by_contra H
    exact (D3BornInfeld.sq_positive (sub_ne_zero.mpr H)).ne' B
  · intro H;subst c
    rw [←pow_two,vNorm_sq]
    simp [D,D3BornInfeld.sq]

theorem vector_attraction_nonnegative(b c:Vec):0≤exchangeCoeff b c:=by
  rw [actual_vector_exchange_square]
  exact div_nonneg (sq_nonneg _) (mul_nonneg (vNorm_pos b).le (vNorm_pos c).le)

theorem vector_strict_attraction {b c:Vec}(h:b≠c):0<exchangeCoeff b c:=
  lt_of_le_of_ne (vector_attraction_nonnegative b c)
    (Ne.symm (fun E=>h ((vector_no_force_iff b c).mp E)))

#print axioms actual_vector_trace
#print axioms actual_vector_pair
#print axioms literal_NS_component_pair
#print axioms actual_vector_exchange_square
#print axioms vector_no_force_iff
end AdS5CFT4.Moduli.MagneticPair.Vector
