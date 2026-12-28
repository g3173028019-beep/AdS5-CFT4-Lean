import AdS5CFT4.Protected.SO6SingletSmallRankResidues
/-! Positive source spectral measures of the physical small-rank
quotients. Exact rational rank-two weights and genuine rank-three
Lagrange pole weights sum to one; no zero-norm roots re-enter. -/
noncomputable section
namespace AdS5CFT4.Protected.SixSinglet.SmallRank
open Set

lemma lagrange(a b c t:ℝ)(ab:a≠b)(ac:a≠c)(bc:b≠c):
 numer3 t/39=residue3 a b c*(t-b)*(t-c)+
 residue3 b a c*(t-a)*(t-c)+residue3 c a b*(t-a)*(t-b):=by
 unfold residue3 numer3
 field_simp [sub_ne_zero.mpr ab,sub_ne_zero.mpr ac,sub_ne_zero.mpr bc,
    sub_ne_zero.mpr ab.symm,sub_ne_zero.mpr ac.symm,sub_ne_zero.mpr bc.symm]
 ring

theorem normalized_weights3(a b c:ℝ)(ab:a≠b)(ac:a≠c)(bc:b≠c):
 residue3 a b c+residue3 b a c+residue3 c a b=1:=by
 unfold residue3 numer3
 field_simp [sub_ne_zero.mpr ab,sub_ne_zero.mpr ac,sub_ne_zero.mpr bc,
    sub_ne_zero.mpr ab.symm,sub_ne_zero.mpr ac.symm,sub_ne_zero.mpr bc.symm]
 ring

theorem rank3_partial_fraction(a b c t:ℝ)(ha:P3 a=0)(hb:P3 b=0)(hc:P3 c=0)
 (ab:a≠b)(ac:a≠c)(bc:b≠c)(ht:P3 t≠0):
 numer3 t/(39*P3 t)=residue3 a b c/(t-a)+residue3 b a c/(t-b)+residue3 c a b/(t-c):=by
 have E:=actual_factor a b c ha hb hc ab ac bc t
 have ha':t-a≠0:=by intro K;apply ht;rw [E,K];ring
 have hb':t-b≠0:=by intro K;apply ht;rw [E,K];ring
 have hc':t-c≠0:=by intro K;apply ht;rw [E,K];ring
 have K:residue3 a b c/(t-a)+residue3 b a c/(t-b)+residue3 c a b/(t-c)=
   (residue3 a b c*(t-b)*(t-c)+residue3 b a c*(t-a)*(t-c)+residue3 c a b*(t-a)*(t-b))/
    ((t-a)*(t-b)*(t-c)):=by
   have gen(x y z p q r:ℝ)(hp:p≠0)(hq:q≠0)(hr:r≠0):
       x/p+y/q+z/r=(x*q*r+y*p*r+z*p*q)/(p*q*r):=by
     field_simp [hp,hq,hr] <;>ring
   exact gen _ _ _ _ _ _ ha' hb' hc' 
 rw [K,←lagrange a b c t ab ac bc,E,div_div]

theorem normalized_weights2:(9/209:ℝ)>0 ∧ (200/209:ℝ)>0 ∧ (9/209:ℝ)+200/209=1:=by norm_num

/-- Exact Sylvester square decomposition of the actual
physical Gram, not a positivity assertion about the 4×4
singular presentation. -/
theorem square2(x y:ℝ):2880*x^2+2880*x*y+2160*y^2=
 2880*(x+y/2)^2+1440*y^2:=by ring
theorem square3(x y z:ℝ):4000*x^2+14080*x*y+8320*x*z+
 19200*y^2+11520*y*z+12480*z^2=
 4000*(x+44/25*y+26/25*z)^2+34048/5*(y-61/266*z)^2+1036800/133*z^2:=by ring

#print axioms rank3_partial_fraction
#print axioms normalized_weights3
#print axioms square3
end AdS5CFT4.Protected.SixSinglet.SmallRank
