import AdS5CFT4.SUSY.MixedWardMellin

/-! Complete rational coefficient comparison for mixed 22pp.
These are the six independent original scalar/vector/tensor
exchange coefficients (three graphs in each pairing, with the
mixed crossed graph in its two permutations) together with the
true reduced quartic vertex, *after* stripping A₀=4p(p−1)/(Γp N²)
and the physical polarization factor I=(Y₁·Y₂)²(Y₃·Y₄)^p.

a=(4−S)/2, b=a+p−2, c=(p+2−T)/2, d=2−a−c.
σ=(13)(24)/[(12)(34)], τ=(14)(23)/[(12)(34)].
The explicit coefficient functions below use T for the (13)(24)
exchange, which is conventionally RZ's u. Thus the RZ Ward formula
is compared with its σ,τ arguments interchanged while keeping c,d.
All regular terms are retained. No simultaneous real Mellin
integral or complex inversion theorem is asserted. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedQuartic.FullRational
variable {K:Type*} [Field K] [CharZero K]

def directScalar(a sig tau:K):K:=(sig+tau-1/3)/(2*(a-1))
def directVector(a c d sig tau:K):K:= -(sig-tau)*(c-d)/(2*(a-1))
def directTensor(a c d:K):K:=1/6*((c^2-c*d+d^2)/(a-1)-a)
def mixedScalar(p c sig tau:K):K:=(p-1)*(sig+(p-1)*sig*tau-(p-1)/(p+1)*sig^2)/(2*(c-1))
def mixedVector(p a c d sig tau:K):K:=(2-p-p*a+p*d)/(4*(c-1))*
 (sig-sig*tau-(p-2)/(p+2)*sig^2)
def numerator(p a b d:K):K:=d*b/(2*p)-d^2/2-a*b/2+(p-1)/4*a*d
def mixedTensor(p a b c d sig:K):K:= -2*p/((p+1)*(p+2))*sig^2*(numerator p a b d/(c-1)+c/2)

def quartic(p c d sig tau:K):K:=
 1/2-(p+2)*(sig+tau)/4-3*p/2*sig*tau+p*(sig^2+tau^2)/4-
 (tau-sig*tau)*c-(sig-sig*tau)*d

def direct(a c d sig tau:K):K:=directScalar a sig tau+directVector a c d sig tau+directTensor a c d
def crossed(p a b c d sig tau:K):K:=mixedScalar p c sig tau+mixedVector p a c d sig tau+mixedTensor p a b c d sig
def bulk(p a b c d sig tau:K):K:=
 direct a c d sig tau+crossed p a b c d sig tau+crossed p a b d c tau sig+quartic p c d sig tau

/-- Independently normalized Ward shift rational from RZ, with
physical T/U relabeling tracked explicitly. The next-next-extremal
seed still needs the usual dynamical input; only its rational
comparison with the independently constructed bulk is claimed. -/
def ward(p a b c d sig tau:K):K:=1/2*(
 sig*(-d^2*(d+1)/((1-a)*(1-c)))+
 (1-sig-tau)*(c*d/(1-a))+
 tau*(-c^2*(c+1)/((1-a)*(1-d)))+
 (sig^2-sig*tau-sig)*(b*d/(1-c))+
 (tau^2-sig*tau-tau)*(b*c/(1-d))+
 sig*tau*(-a*b*(b+1)/((1-c)*(1-d))))

theorem full_tree_identity(p a b c d sig tau:K)(hb:b=a+p-2)(hd:d=2-a-c)
 (hp:p≠0)(hp1:p+1≠0)(hp2:p+2≠0)(ha:a≠1)(hc:c≠1)(hD:d≠1):
 bulk p a b c d sig tau=ward p a b c d sig tau:=by
 subst b d
 unfold bulk direct crossed directScalar directVector directTensor mixedScalar mixedVector mixedTensor numerator quartic ward
 have A:a-1≠0:=sub_ne_zero.mpr ha
 have C:c-1≠0:=sub_ne_zero.mpr hc
 have D:2-a-c-1≠0:=sub_ne_zero.mpr hD
 have A':1-a≠0:=sub_ne_zero.mpr (Ne.symm ha)
 have C':1-c≠0:=sub_ne_zero.mpr (Ne.symm hc)
 have D':1-(2-a-c)≠0:=sub_ne_zero.mpr (Ne.symm hD)
 field_simp [hp,hp1,hp2,A,C,D,A',C',D'] <;>ring

/-- This equivalent reduced contact coefficient is the sum of the
four actual labeled vertices. The independent source reduction
gives L=-C/4+S/4 and M=p/8[−I+(p+6)C+(3p−4)S−pΥ]. -/
def L(sig tau:K):K:= -(tau-sig*tau)/4
def M(p sig tau:K):K:=p/8*(-1+(p+6)*tau+(3*p-4)*sig*tau-p*sig^2)
theorem quartic_from_labels(p c d sig tau:K)(hp:p≠0):
 -(4*p*(L sig tau+L tau sig)+2*(M p sig tau+M p tau sig)-4*p*(L sig tau*c+L tau sig*d))/p=
 quartic p c d sig tau:=by
 unfold L M quartic
 field_simp [hp];ring

theorem full_tree_RZ(p a b c d sig tau:K)(hb:b=a+p-2)(hd:d=2-a-c)
 (hp:p≠0)(hp1:p+1≠0)(hp2:p+2≠0)(ha:a≠1)(hc:c≠1)(hD:d≠1):
 bulk p a b c d sig tau=1/2*AdS5CFT4.SUSY.MixedWardMellin.reduced a b c d tau sig:=by
 rw [full_tree_identity p a b c d sig tau hb hd hp hp1 hp2 ha hc hD]
 unfold ward AdS5CFT4.SUSY.MixedWardMellin.reduced AdS5CFT4.Protected.MultipletWard.six
 ring
#print axioms full_tree_RZ
#print axioms full_tree_identity
#print axioms quartic_from_labels
end AdS5CFT4.Protected.MixedQuartic.FullRational
