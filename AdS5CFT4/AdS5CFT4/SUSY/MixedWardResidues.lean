import AdS5CFT4.SUSY.MixedWardMellin
/-! Three physical Mellin pole numerators required by the full
22pp Ward difference solution. The six invariant structures
are those of MixedWardPolarization. Multiplication by the
respective simple denominator and extension at the pole
is explicit; no coincident channel pole is cancelled by
substituting total-field inverses at zero. Absolute normalization
and independent original Witten-exchange sum remain separate. -/
noncomputable section
namespace AdS5CFT4.SUSY.MixedWardMellin

def clearA {K:Type*}[Field K](a b c d S T:K):K:=
 -T*d^2*(d+1)/(1-c)+(1-S-T)*c*d-S*c^2*(c+1)/(1-d)+
 (1-a)*((T^2-S*T-T)*b*d/(1-c)+(S^2-S*T-S)*b*c/(1-d)-
  S*T*a*b*(b+1)/((1-c)*(1-d)))
def clearC {K:Type*}[Field K](a b c d S T:K):K:=
 -T*d^2*(d+1)/(1-a)+(T^2-S*T-T)*b*d-S*T*a*b*(b+1)/(1-d)+
 (1-c)*((1-S-T)*c*d/(1-a)-S*c^2*(c+1)/((1-a)*(1-d))+
   (S^2-S*T-S)*b*c/(1-d))
def clearD {K:Type*}[Field K](a b c d S T:K):K:=
 -S*c^2*(c+1)/(1-a)+(S^2-S*T-S)*b*c-S*T*a*b*(b+1)/(1-c)+
 (1-d)*(-T*d^2*(d+1)/((1-a)*(1-c))+(1-S-T)*c*d/(1-a)+
  (T^2-S*T-T)*b*d/(1-c))

theorem clear_A {K:Type*}[Field K](a b c d S T:K)
 (ha:a≠1)(hc:c≠1)(hd:d≠1):
 (1-a)*reduced a b c d S T=clearA a b c d S T:=by
 unfold reduced clearA AdS5CFT4.Protected.MultipletWard.six
 field_simp [sub_ne_zero.mpr ha.symm,sub_ne_zero.mpr hc.symm,sub_ne_zero.mpr hd.symm]
 ring
theorem clear_C {K:Type*}[Field K](a b c d S T:K)
 (ha:a≠1)(hc:c≠1)(hd:d≠1):
 (1-c)*reduced a b c d S T=clearC a b c d S T:=by
 unfold reduced clearC AdS5CFT4.Protected.MultipletWard.six
 field_simp [sub_ne_zero.mpr ha.symm,sub_ne_zero.mpr hc.symm,sub_ne_zero.mpr hd.symm]
 ring
theorem clear_D {K:Type*}[Field K](a b c d S T:K)
 (ha:a≠1)(hc:c≠1)(hd:d≠1):
 (1-d)*reduced a b c d S T=clearD a b c d S T:=by
 unfold reduced clearD AdS5CFT4.Protected.MultipletWard.six
 field_simp [sub_ne_zero.mpr ha.symm,sub_ne_zero.mpr hc.symm,sub_ne_zero.mpr hd.symm]
 ring

def resA {K:Type*}[CommRing K](c d S T:K):K:=
 -T*d*(d+1)+(1-S-T)*c*d-S*c*(c+1)
def resC {K:Type*}[CommRing K](a b d S T:K):K:=
 -T*d*(d+1)+(T^2-S*T-T)*b*d-S*T*b*(b+1)
def resD {K:Type*}[CommRing K](a b c S T:K):K:=
 -S*c*(c+1)+(S^2-S*T-S)*b*c-S*T*b*(b+1)

theorem physical_s_pole {K:Type*}[Field K](b c d S T:K)
 (E:c+d=1)(hc:c≠0)(hd:d≠0):clearA 1 b c d S T=resA c d S T:=by
 unfold clearA resA
 rw [show 1-c=d by linear_combination -E,show 1-d=c by linear_combination -E]
 field_simp [hc,hd];ring

theorem physical_t_pole {K:Type*}[Field K](a b d S T:K)
 (E:a+d=1)(ha:a≠0)(hd:d≠0):clearC a b 1 d S T=resC a b d S T:=by
 unfold clearC resC
 rw [show 1-a=d by linear_combination -E,show 1-d=a by linear_combination -E]
 field_simp [ha,hd];ring

theorem physical_u_pole {K:Type*}[Field K](a b c S T:K)
 (E:a+c=1)(ha:a≠0)(hc:c≠0):clearD a b c 1 S T=resD a b c S T:=by
 unfold clearD resD
 rw [show 1-a=c by linear_combination -E,show 1-c=a by linear_combination -E]
 field_simp [ha,hc];ring

/-- Exchange of the two crossed channels and their genuine
polarization monomials. The disconnected protected terms and
their respective contour prescriptions do not enter. -/
theorem crossed_residue {K:Type*}[CommRing K](a b x S T:K):
 resC a b x S T=resD a b x T S:=by unfold resC resD;ring

#print axioms clear_A
#print axioms physical_s_pole
#print axioms physical_t_pole
#print axioms physical_u_pole
#print axioms crossed_residue
end AdS5CFT4.SUSY.MixedWardMellin
