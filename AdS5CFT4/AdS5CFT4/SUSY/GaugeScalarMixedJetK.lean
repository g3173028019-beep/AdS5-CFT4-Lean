import AdS5CFT4.SUSY.GaugeScalarMixedJetSpectrum
import AdS5CFT4.SUSY.FullMixedFlavorTraceAction
import AdS5CFT4.SUSY.SingletonRaising
/-! Selected actual collinear conformal lowering. The
one-site K=b-annihilator a-annihilator fixes the raw
derivative coefficient (3 for F, 1 for Z, 2 for ψ).
The finite-color action below uses the actual graded
flavor-on-trace map in the measured normalized basis. -/
noncomputable section
namespace AdS5CFT4.SUSY.GaugeScalarMixed.JetTrace
open FullMixed Singleton
open BigOperators
set_option maxRecDepth 2000
def abOcc(a b:ℕ):BI→₀ℕ:=Finsupp.single (.inl (0:Fin 2)) a+Finsupp.single (.inr (0:Fin 2)) b
lemma dec_a(a b:ℕ):abOcc a b-Finsupp.single (.inl (0:Fin 2)) 1=abOcc (a-1) b:=by
 ext i
 rcases i with i|i <;>fin_cases i <;>simp [abOcc,Finsupp.tsub_apply,Finsupp.add_apply,Finsupp.single_apply]
lemma dec_b(a b:ℕ):abOcc a b-Finsupp.single (.inr (0:Fin 2)) 1=abOcc a (b-1):=by
 ext i
 rcases i with i|i <;>fin_cases i <;>simp [abOcc,Finsupp.tsub_apply,Finsupp.add_apply,Finsupp.single_apply]
theorem actual_Kraw(a b:ℕ)(s:Finset (Fin 4)):
 K 0 0 (basis (abOcc a b,s))=((a:ℂ)*(b:ℂ)) • basis (abOcc (a-1) (b-1),s):=by
 rw [K,Module.End.mul_apply,annih_basis,dec_a,map_smul,annih_basis,dec_b,smul_smul]
 simp [abOcc,Finsupp.add_apply,Finsupp.single_apply]
def baseA(N:ℕ):Mix 4 4 N:=scale2 • traceMode (.inl 0,.inl 2)
def baseB(N:ℕ):Mix 4 4 N:=traceMode (.inr 0,.inr 2)
def Kjet(N:ℕ):Op 4 4 N:=
 (3*scale2/scale6) • flavorE (.inl 0) (.inl 1)+
 flavorE (.inl 2) (.inl 3)+
 (2/scale2) • flavorE (.inr 0) (.inr 1)+
 (2/scale2) • flavorE (.inr 2) (.inr 3)
lemma kflavor_even(c d e:Label 4 4)(H:FullMixed.odd c=FullMixed.odd d):flavorSign c d e=1:=by
 unfold flavorSign koszul
 rw [H]
 by_cases B:FullMixed.odd d && FullMixed.odd e <;>simp [B]
lemma K_A1(N:ℕ):Kjet N (A1 N)=(3:ℂ) • baseA N:=by
 have R:A1 N=scale6 • traceMode (.inl 1,.inl 2):=by simp [A1,state,taggedTrace,tag,siteLetter,factor]
 have U:Kjet N (traceMode (.inl 1,.inl 2))=(3*scale2/scale6) • traceMode (.inl 0,.inl 2):=by
  simp [Kjet,LinearMap.add_apply,LinearMap.smul_apply,actual_flavor_trace,flavorSign,koszul,FullMixed.odd]
 rw [R,map_smul,U,smul_smul,baseA,smul_smul]
 have T:scale6*(3*scale2/scale6)=3*scale2:=by field_simp [scale6_ne]
 rw [T]
lemma K_A2(N:ℕ):Kjet N (A2 N)=baseA N:=by
 have R:A2 N=scale2 • traceMode (.inl 3,.inl 0):=by simp [A2,state,taggedTrace,tag,siteLetter,factor]
 have U:Kjet N (traceMode (.inl 3,.inl 0))=traceMode (.inl 2,.inl 0):=by
  simp [Kjet,LinearMap.add_apply,LinearMap.smul_apply,actual_flavor_trace,flavorSign,koszul,FullMixed.odd]
 rw [R,map_smul,U,baseA]
 have E:=actual_trace_exchange (N:=N) ((.inl 0,.inl 2):LPair 4 4)
 simpa [swapLabels,koszul,FullMixed.odd] using congrArg (fun w:Mix 4 4 N=>scale2 • w) E
lemma K_B1(N:ℕ):Kjet N (B1 N)=(2:ℂ) • baseB N:=by
 have R:B1 N=scale2 • traceMode (.inr 1,.inr 2):=by simp [B1,state,taggedTrace,tag,siteLetter,factor]
 have U:Kjet N (traceMode (.inr 1,.inr 2))=(2/scale2) • traceMode (.inr 0,.inr 2):=by
  simp [Kjet,LinearMap.add_apply,LinearMap.smul_apply,actual_flavor_trace,flavorSign,koszul,FullMixed.odd]
 rw [R,map_smul,U,smul_smul,baseB]
 have T:scale2*(2/scale2)=2:=by field_simp [scale2_ne]
 rw [T]
lemma K_B2(N:ℕ):Kjet N (B2 N)=(2:ℂ) • baseB N:=by
 have R:B2 N= -scale2 • traceMode (.inr 3,.inr 0):=by simp [B2,state,taggedTrace,tag,siteLetter,factor]
 have U:Kjet N (traceMode (.inr 3,.inr 0))=(2/scale2) • traceMode (.inr 2,.inr 0):=by
  simp [Kjet,LinearMap.add_apply,LinearMap.smul_apply,actual_flavor_trace,flavorSign,koszul,FullMixed.odd]
 rw [R,map_smul,U,smul_smul,baseB]
 have E:scale2*(2/scale2)=2:=by field_simp [scale2_ne]
 have T:=actual_trace_exchange (N:=N) ((.inr 0,.inr 2):LPair 4 4)
 simp [swapLabels,koszul,FullMixed.odd] at T
 rw [T,neg_mul,E]
 module
theorem selected_primaries(N:ℕ):Kjet N (X1 N)=0∧Kjet N (B1 N-B2 N)=0:=by
 unfold X1
 rw [map_sub,map_smul,K_A1,K_A2,map_sub,K_B1,K_B2]
 constructor <;>module
theorem descendant_read(N:ℕ):
 Kjet N (Z0 N)=(4:ℂ) • (baseA N-baseB N) ∧
 Kjet N (A1 N+A2 N+(2:ℂ) • B1 N+(2:ℂ) • B2 N)=(4:ℂ) • (baseA N+(2:ℂ) • baseB N):=by
 unfold Z0
 simp only [map_add,map_sub,map_smul,K_A1,K_A2,K_B1,K_B2]
 constructor <;>module
#print axioms actual_Kraw
#print axioms selected_primaries
#print axioms descendant_read
end AdS5CFT4.SUSY.GaugeScalarMixed.JetTrace
