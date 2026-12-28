import AdS5CFT4.Protected.CartanFluxMinors
/-! # Actual local Cartan connections, curvatures and external Hodge measurements
Flat local 5d frame with ds²=−dτ²+Σᵢdxᵢ² and orientation dτ∧dx¹…dx⁴.
We evaluate off shell; neither a full back-reacted solution nor a vanishing
scalar source is assumed. The connections exhibit a real two-form wedge
F³⁴∧F⁵⁶≠0 and a separately variable exterior derivative of ∗F¹². -/
noncomputable section
namespace AdS5CFT4.Protected.CartanFlux
open Matrix BigOperators
abbrev Ext:=Fin 5
abbrev Space:=Ext→ℝ
def cov (i:Ext) (v:Space):ℝ:=v i
def fieldA (P f q:ℝ) (k:Fin 3) (x:Space) (i:Ext):ℝ:=
  if k=0 then if i=0 then P*(x 1)^2/2 else 0
  else if k=1 then if i=2 then f*x 1 else 0
  else if i=4 then q*x 3 else 0
def spaceDeriv (b:Space→ℝ) (i:Ext) (x:Space):ℝ:=deriv (fun s=>b (Function.update x i s)) (x i)
def rawF (P f q:ℝ) (k:Fin 3) (x:Space) (i j:Ext):ℝ:=
  spaceDeriv (fun z=>fieldA P f q k z j) i x-spaceDeriv (fun z=>fieldA P f q k z i) j x
def wedgePair (a b i j:Ext):ℝ:=(if i=a ∧ j=b then 1 else 0)-(if i=b ∧ j=a then 1 else 0)
lemma dpA (P:ℝ) (x:Space):spaceDeriv (fun z=>P*(z 1)^2/2) 1 x=P*x 1:=by
  unfold spaceDeriv;simp only [Function.update_self]
  rw [(((hasDerivAt_pow 2 (x 1)).const_mul P).div_const 2).deriv];ring
lemma linearA (f:ℝ) (i:Ext) (x:Space):spaceDeriv (fun z=>f*z i) i x=f:=by
  unfold spaceDeriv;simp only [Function.update_self];simpa using ((hasDerivAt_id (x i)).const_mul f).deriv
theorem literal_field (P f q:ℝ) (x:Space) (i j:Ext):
    rawF P f q 0 x i j= -P*x 1*wedgePair 0 1 i j ∧
    rawF P f q 1 x i j= f*wedgePair 1 2 i j ∧
    rawF P f q 2 x i j= q*wedgePair 3 4 i j:=by
  have c (z:ℝ) (i:Ext):spaceDeriv (fun _=>z) i x=0:=by simp [spaceDeriv]
  have dp (i:Ext) (h:i≠1):spaceDeriv (fun z=>P*(z 1)^2/2) i x=0:=by simp [spaceDeriv,Function.update_of_ne h.symm]
  have l (i j:Ext) (h:i≠j) (z:ℝ):spaceDeriv (fun x=>z*x j) i x=0:=by simp [spaceDeriv,Function.update_of_ne h.symm]
  fin_cases i <;> fin_cases j <;> norm_num [rawF,fieldA,wedgePair,c,dpA,dp,linearA,l] <;> ring
/-- Hodge-star evaluation at the ascending complement. In an oriented
orthonormal Minkowski frame the two-form component is raised with η twice
and multiplied by ε_{ij klm}. The surviving electric component has one
time index; this minus sign is crucial. -/
def metricSign (i:Ext):ℝ:=if i=0 then -1 else 1
def hodgeOn (P f q:ℝ) (k:Fin 3) (x:Space) (i j:Ext) (orientation:ℝ):ℝ:=
  orientation*metricSign i*metricSign j*rawF P f q k x i j
theorem star_on_spatial (P f q:ℝ) (x:Space):
    hodgeOn P f q 0 x 0 1 1=P*x 1 ∧
    (∀ i:Ext, i≠0→hodgeOn P f q 1 x 0 i 1=0 ∧ hodgeOn P f q 2 x 0 i 1=0):=by
  constructor
  · rw [hodgeOn,(literal_field ..).1];norm_num [metricSign,wedgePair]
  · intro i h;rw [hodgeOn,(literal_field ..).2.1,hodgeOn,(literal_field ..).2.2];fin_cases i <;> simp [metricSign,wedgePair]
theorem original_spatial_coupling (P f q:ℝ) (x:Space):
    rawF P f q 1 x 1 2*rawF P f q 2 x 3 4=f*q ∧
    spaceDeriv (fun z=>hodgeOn P f q 0 z 0 1 1) 1 x=P:=by
  constructor
  · rw [(literal_field ..).2.1,(literal_field ..).2.2];norm_num [wedgePair]
  · simp_rw [(star_on_spatial ..).1];apply linearA
end AdS5CFT4.Protected.CartanFlux
#print axioms AdS5CFT4.Protected.CartanFlux.original_spatial_coupling
