import AdS5CFT4.SUSY.RChannelRootCasimir

/-! Exact chain rule between the physical paired-invariant
and two-root SO(6) Casimir symbols. Also verify the matching
SU(4) highest-weight root-lattice value in the standard
fundamental weight convention. No assumption of a complete
character decomposition or orthogonality measure. -/
noncomputable section
namespace AdS5CFT4.SUSY.RChannel

def sigRoot(a b:ℂ):ℂ:=a*b
def tauRoot(a b:ℂ):ℂ:=(1-a)*(1-b)
def pairSymbol(s t Fs Ft Fss Fst Ftt:ℂ):ℂ:=
 (1-s-t)*(s*Fss+t*Ftt+Fs+Ft)-4*s*t*Fst-4*(s*Fs+t*Ft)

def rootSymbol(a b Fa Fb Faa Fbb:ℂ):ℂ:=
 (a-b)*(a*(1-a)*Faa+(1-2*a)*Fa+b*(1-b)*Fbb+(1-2*b)*Fb)+
 2*(a*(1-a)*Fa-b*(1-b)*Fb)

theorem actual_chain(a b Fs Ft Fss Fst Ftt:ℂ):
 rootSymbol a b (b*Fs+(b-1)*Ft) (a*Fs+(a-1)*Ft)
 (b^2*Fss+2*b*(b-1)*Fst+(b-1)^2*Ftt)
 (a^2*Fss+2*a*(a-1)*Fst+(a-1)^2*Ftt)=
 (a-b)*pairSymbol (sigRoot a b) (tauRoot a b) Fs Ft Fss Fst Ftt:=by
 unfold rootSymbol pairSymbol sigRoot tauRoot
 ring

/-- Four-coordinate standard A3 root lattice. A highest weight
has neighboring differences equal to its Dynkin labels. -/
def highWeight(n m:ℕ):Fin 4→ℝ:=![n,m,-(m:ℝ),-(n:ℝ)]
def rho:Fin 4→ℝ:=![3/2,1/2,-1/2,-3/2]
def dynkin(i:Fin 3)(v:Fin 4→ℝ):ℝ:=v (Fin.castSucc i)-v i.succ
def suCasimir(v:Fin 4→ℝ):ℝ:=1/2*∑i:Fin 4,v i*(v i+2*rho i)

theorem high_weight_labels(n m:ℕ)(h:m≤n):
 (∑i:Fin 4,highWeight n m i)=0∧
 dynkin 0 (highWeight n m)=((n-m:ℕ):ℝ)∧
 dynkin 1 (highWeight n m)=2*(m:ℝ)∧
 dynkin 2 (highWeight n m)=((n-m:ℕ):ℝ):=by
 simp [highWeight,dynkin,Fin.sum_univ_four,Nat.cast_sub h]
 <;> ring_nf <;> simp

theorem actual_R_value(n m:ℕ):suCasimir (highWeight n m)=(n:ℝ)*(n+3)+(m:ℝ)*(m+1):=by
 unfold suCasimir
 simp [rho,highWeight,Fin.sum_univ_four]
 ring

#print axioms actual_chain
#print axioms high_weight_labels
#print axioms actual_R_value
end AdS5CFT4.SUSY.RChannel
