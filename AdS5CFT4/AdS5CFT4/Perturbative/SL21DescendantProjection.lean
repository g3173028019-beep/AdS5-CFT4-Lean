import AdS5CFT4.Perturbative.SL21MeasuredSpectrum

/-! Distinguish actual collinear conformal descendants from
new two-site harmonic eigenvectors, using the true singleton
K=a-annihilation times b-annihilation. Also record the graded
cyclic projection for one boson and one fermion. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HarmonicCut.SL21
open Complex HarmonicCut AdS5CFT4.SUSY.Singleton
open scoped TensorProduct

theorem K_at_derivative(s t:Bool):
    K 0 0 (physState t s t)=(gramDiag s t:ℂ) • basis (plainOcc t s):=by
  unfold K physState
  rw [Module.End.mul_apply]
  rw [actual_occ]
  simp only [annih_basis,map_smul]
  cases s <;>cases t <;>
    norm_num [plainOcc,gramDiag,Finsupp.single_apply,Finsupp.add_apply,Finsupp.tsub_apply,smul_smul] <;>
      congr 2 <;>ext i <;>rcases i with i|i <;>fin_cases i <;>
        norm_num [Finsupp.single_apply,Finsupp.add_apply,Finsupp.tsub_apply]

theorem K_other_site(s t:Bool):K 0 0 (physState (!t) s t)=0:=by
  rw [←unaffected_occupied]
  unfold K plainOcc
  rw [Module.End.mul_apply,annih_basis,map_smul,annih_basis]
  cases s <;>cases t <;>simp [Finsupp.single_apply,Finsupp.tsub_apply,smul_smul]

def signCanon(s:Bool):ℂ:=if s then -1 else 1
abbrev twoFock:=Fock ⊗[ℂ] Fock
def paired(s t:Bool):twoFock:=
  signCanon s • (physState false s t ⊗ₜ[ℂ] physState true s t)
def seedPair(s:Bool):twoFock:=
  signCanon s • (basis (plainOcc false s) ⊗ₜ[ℂ] basis (plainOcc true s))

def totalP:Module.End ℂ twoFock:=
  TensorProduct.map (P 0 0) LinearMap.id+TensorProduct.map LinearMap.id (P 0 0)
def totalK:Module.End ℂ twoFock:=
  TensorProduct.map (K 0 0) LinearMap.id+TensorProduct.map LinearMap.id (K 0 0)

theorem Pseed(s:Bool):totalP (seedPair s)=paired s false+paired s true:=by
  unfold totalP seedPair paired
  simp only [LinearMap.add_apply,map_smul,TensorProduct.map_tmul,LinearMap.id_apply]
  rw [←smul_add,total_translation]

theorem Kpaired(s t:Bool):totalK (paired s t)=(gramDiag s t:ℂ) •seedPair s:=by
  unfold totalK paired seedPair
  simp only [LinearMap.add_apply,map_smul,TensorProduct.map_tmul,LinearMap.id_apply]
  cases t
  · have E:K 0 0 (physState true s false)=0:=K_other_site s false
    have U:physState true s false=basis (plainOcc true s):=(unaffected_occupied s false).symm
    rw [K_at_derivative,E,U]
    simp [TensorProduct.smul_tmul',smul_smul,mul_comm]
  · have E:K 0 0 (physState false s true)=0:=K_other_site s true
    have U:physState false s true=basis (plainOcc false s):=(unaffected_occupied s true).symm
    rw [E,K_at_derivative,U]
    simp [TensorProduct.tmul_smul,smul_smul,mul_comm]

def physicalTensor(v:Fin 4→ℂ):twoFock:=∑i,v i • paired (label i).1 (label i).2

theorem unprotected_descendant:
    physicalTensor vDescendant=totalP (seedPair false+seedPair true):=by
  rw [map_add,Pseed,Pseed]
  simp [physicalTensor,vDescendant,label,Fin.sum_univ_succ]
  abel_nf
  <;>norm_num [zsmul_eq_mul]

theorem two_primary_K_zero:
    totalK (physicalTensor vPrimary2)=0∧totalK (physicalTensor vPrimary3)=0:=by
  unfold physicalTensor
  simp only [map_sum,map_smul,Kpaired,smul_smul]
  constructor <;>simp [vPrimary2,vPrimary3,label,gramDiag,Fin.sum_univ_succ] <;>module

def flipSites(w:List Leg):List Leg:=w.map fun z=>(!z.1,z.2)

theorem graded_flip(s t:Bool):val (flipSites (basisWord s t))= -basisState (!s) (!t):=by
  change val (actualWord (!(!s)) (!t) (!t) (!s) true false)=_
  have H:physical (actualWord (!(!s)) (!t) (!t) (!s) true false):=by
    cases s <;>cases t <;>norm_num [physical,actualWord,siteCharge,charge]
  rw [normalize_occupied _ _ _ _ _ _ (by decide) H]
  rfl

def cyclicCoefficient(v:Fin 4→ℂ):Fin 4→ℂ:=fun i=> -v ⟨3-i.val,by omega⟩

theorem cyclic_eigenvectors:
    cyclicCoefficient vProtected=vProtected∧cyclicCoefficient vPrimary3=vPrimary3∧
    cyclicCoefficient vDescendant= -vDescendant∧cyclicCoefficient vPrimary2= -vPrimary2:=by
  refine ⟨?_,?_,?_,?_⟩ <;>funext i <;>fin_cases i <;>norm_num [cyclicCoefficient,vProtected,
    vPrimary3,vDescendant,vPrimary2,Pi.neg_apply]

#print axioms unprotected_descendant
#print axioms two_primary_K_zero
#print axioms graded_flip
#print axioms cyclic_eigenvectors
end AdS5CFT4.Perturbative.HarmonicCut.SL21
