import AdS5CFT4.Protected.RoundFiveMoments
import Mathlib.Data.Nat.Choose.Multinomial

/-! # All complex linear spherical moments, including cancellations
Expanding the three complex planes at their actual spherical measure gives
a single nonzero multinomial diagonal. This includes arbitrary complex
polarizations and arbitrary even total degree. -/
noncomputable section
namespace AdS5CFT4.Protected.RoundFive
open MeasureTheory Set
open scoped BigOperators ComplexConjugate
abbrev Flavor:=Fin 3→ℂ
abbrev Row:=Fin 3→ℕ
def inds (m:ℕ):Finset Row:=Finset.piAntidiag Finset.univ m
def multi (u:Row):ℕ:=Nat.multinomial Finset.univ u
def invRow (u:Row):Ex:=Finsupp.equivFunOnFinite.symm u
def w (u:Row) (s:S):ℂ:=Gaussian.wave (invRow u) (fun i=>s.val i)
def coeff (A:Flavor) (u:Row):ℂ:=(multi u:ℂ)*∏i,A i^u i
def field (A:Flavor) (z:Fin 3→ℂ):ℂ:=∑i,A i*z i
def holField (A:Flavor) (s:S):ℂ:=field A (fun i=>s.val i)
def covariance (A B:Flavor):ℂ:=∑i,A i*conj (B i)
def mixedField (A B:Flavor) (s:S):ℂ:=holField A s+conj (holField B s)
lemma in_inds (u:Row) (m:ℕ):u∈inds m ↔ (∑i,u i)=m:=by simp [inds,Finset.mem_piAntidiag]
lemma continuous_w (u:Row):Continuous (w u):=by
 unfold w Gaussian.wave
 exact continuous_finsetProd _ (fun i _=>((PiLp.continuous_apply 2 _ i).comp continuous_subtypeVal).pow _)
lemma holContinuous (A:Flavor):Continuous (holField A):=by
 unfold holField field;exact continuous_finsetSum _ fun i _=>continuous_const.mul ((PiLp.continuous_apply 2 _ i).comp continuous_subtypeVal)
lemma mixContinuous (A B:Flavor):Continuous (mixedField A B):=
 (holContinuous A).add (Complex.continuous_conj.comp (holContinuous B))
lemma mean_smul (c:ℂ) (f:S→ℂ):mean (fun s=>c*f s)=c*mean f:=by
 rw [mean,integral_const_mul,mean];ring
lemma mean_sum {ι:Type*} (S':Finset ι) (f:ι→S→ℂ) (hf:∀ i∈S',Continuous (f i)):
 mean (fun s=>∑i∈S',f i s)=∑i∈S',mean (f i):=by
 simp only [mean,integral_finsetSum _ (fun i hi=>(hf i hi).integrable_of_hasCompactSupport
   (HasCompactSupport.of_compactSpace _)),Finset.mul_sum]
lemma coeff_sum (A:Flavor) (n:ℕ):(∑i,A i)^n=∑u∈inds n,coeff A u:=by
 simpa only [inds,coeff,multi] using
   Finset.sum_pow_eq_sum_piAntidiag Finset.univ A n
lemma field_pow (A:Flavor) (n:ℕ) (s:S):(holField A s)^n=∑u∈inds n,coeff A u*w u s:=by
 change (∑i,A i*s.val i)^n=_
 rw [coeff_sum];apply Finset.sum_congr rfl;intro u _
 simp [coeff,w,Gaussian.wave,invRow,mul_pow,Finset.prod_mul_distrib,mul_assoc]
private lemma expand {m p n:ℕ} (h:m+p=2*n) (A B:Flavor):
 mean (fun s=>holField A s^m*conj (holField B s)^p)=
 (2:ℂ)/(n+2).factorial*(∑u∈inds m,∑v∈inds p,
   (coeff A u*conj (coeff B v))*(if v=u then (Gaussian.multiplicity (invRow u):ℂ) else 0)):=by
 let term (u v:Row) (s:S):=(coeff A u*conj (coeff B v))*flatPair (invRow v) (invRow u) s.val
 have continuous (u v:Row):Continuous (term u v):=continuous_const.mul
   ((Complex.continuous_conj.comp (continuous_w v)).mul (continuous_w u))
 have eq (s:S):holField A s^m*conj (holField B s)^p=∑u∈inds m,∑v∈inds p,term u v s:=by
   rw [←map_pow,field_pow,field_pow,map_sum,Finset.sum_mul]
   apply Finset.sum_congr rfl;intro u _;rw [Finset.mul_sum]
   apply Finset.sum_congr rfl;intro v _;rw [map_mul];unfold term flatPair w;ring
 simp_rw [eq]
 rw [mean_sum _ (fun u s=>∑v∈inds p,term u v s) (fun u _=>continuous_finsetSum _ (fun v _=>continuous u v)),Finset.mul_sum]
 apply Finset.sum_congr rfl;intro u hu
 rw [mean_sum _ (term u) (fun v _=>continuous u v),Finset.mul_sum]
 apply Finset.sum_congr rfl;intro v hv
 have hd:deg (invRow v)+deg (invRow u)=2*n:=by
   change (∑i,v i)+(∑i,u i)=_;rw [(in_inds _ _).mp hv,(in_inds _ _).mp hu];omega
 rw [show mean (term u v)=_ from mean_smul _ (fun s=>flatPair (invRow v) (invRow u) s.val),
   coordinate_pair _ _ hd]
 by_cases he:v=u
 · subst v;simp only [if_true];ring
 · have ne:invRow v≠invRow u:=fun e=>he (Finsupp.equivFunOnFinite.symm.injective e)
   simp [he,ne]
private lemma coeff_pair (A B:Flavor) {u:Row} {m:ℕ} (hu:u∈inds m):
 (coeff A u*conj (coeff B u))*(Gaussian.multiplicity (invRow u):ℂ)=
 (m.factorial:ℂ)*coeff (fun i=>A i*conj (B i)) u:=by
 have hn:Gaussian.multiplicity (invRow u)*multi u=m.factorial:=by
   exact (Nat.multinomial_spec Finset.univ u).trans (congrArg Nat.factorial ((in_inds _ _).mp hu))
 have hc:((Gaussian.multiplicity (invRow u):ℕ):ℂ)*(multi u:ℂ)=(m.factorial:ℂ):=by exact_mod_cast hn
 simp [coeff,map_prod,map_mul,map_pow,mul_pow,Finset.prod_mul_distrib]
 linear_combination (multi u:ℂ)*(∏i,A i^u i)*(∏i,conj (B i)^u i)*hc
theorem hol_pair {m p n:ℕ} (h:m+p=2*n) (A B:Flavor):
 mean (fun s=>holField A s^m*conj (holField B s)^p)=
 if m=p then (2:ℂ)/(n+2).factorial*m.factorial*covariance A B^m else 0:=by
 rw [expand h]
 by_cases he:m=p
 · subst p;rw [if_pos rfl,mul_assoc];congr 1
   rw [show covariance A B^m=∑u∈inds m,coeff (fun i=>A i*conj (B i)) u from coeff_sum _ _,Finset.mul_sum]
   apply Finset.sum_congr rfl;intro u hu
   rw [Finset.sum_eq_single u]
   · simpa using coeff_pair A B hu
   · intro v _ hv;simp [hv]
   · exact fun hn=>False.elim (hn hu)
 · rw [if_neg he]
   have e (u:Row) (hu:u∈inds m) (v:Row) (hv:v∈inds p):v≠u:=by
     rintro rfl;exact he (((in_inds _ _).mp hu).symm.trans ((in_inds _ _).mp hv))
   rw [Finset.sum_eq_zero (fun u hu=>Finset.sum_eq_zero (fun v hv=>by simp [e u hu v hv])),mul_zero]
def radialMultiplier (n:ℕ):ℂ:=((2*n).choose n:ℂ)*(2/(n+2).factorial)*(n.factorial:ℂ)
theorem powerMean (A B:Flavor) (n:ℕ):
 mean (fun s=>mixedField A B s^(2*n))=radialMultiplier n*covariance A B^n:=by
 let F (i:ℕ) (s:S):=holField A s^i*conj (holField B s)^(2*n-i)
 let c (i:ℕ):ℂ:=(2*n).choose i
 have e (s:S):mixedField A B s^(2*n)=∑i∈Finset.range (2*n+1),c i*F i s:=by
   rw [mixedField,add_pow];apply Finset.sum_congr rfl;intro i _;unfold F c;ring
 have cF (i:ℕ):Continuous (F i):=(holContinuous A|>.pow i).mul ((Complex.continuous_conj.comp (holContinuous B)).pow _)
 simp_rw [e];rw [mean_sum _ (fun i s=>c i*F i s) (fun i _=>continuous_const.mul (cF i))]
 simp_rw [mean_smul]
 rw [Finset.sum_eq_single n]
 · dsimp [F,c];rw [show 2*n-n=n by omega,hol_pair (n:=n) (by omega),if_pos rfl];unfold radialMultiplier;ring
 · intro i hi ne;have hi':i≤2*n:=by have:=Finset.mem_range.mp hi;omega
   rw [show mean (F i)=0 from by rw [show F i=_ from rfl,hol_pair (n:=n) (by omega),if_neg (by omega)],mul_zero]
 · exact fun hn=>False.elim (hn (Finset.mem_range.mpr (by omega)))
end AdS5CFT4.Protected.RoundFive
#print axioms AdS5CFT4.Protected.RoundFive.hol_pair
#print axioms AdS5CFT4.Protected.RoundFive.powerMean
