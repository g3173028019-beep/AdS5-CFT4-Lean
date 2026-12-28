import AdS5CFT4.Localization.DefectQuarticSource
/-! # Literal four-leg coefficient of products of two field bilinears.
Reuse the independently certified four-source monomial/24-assignment
bookkeeping from the defect calculation, not its NG dynamics. For
arbitrary nonsymmetric bilinears this evaluates the complete actual
MvPolynomial quartic coefficient into its three pairing channels.
-/ 
noncomputable section
namespace AdS5CFT4.Perturbative.NearBMN
open Finset MvPolynomial Finsupp
open AdS5CFT4.Localization.DefectQuarticSource
abbrev BForm := Fin 4→Fin 4→ℂ
abbrev Poly := MvPolynomial (Fin 4) ℂ

def bi (f : BForm) : Poly :=
  ∑ ij : Fin 4×Fin 4, monomial (single ij.1 1+single ij.2 1) (f ij.1 ij.2)

def quartic (f g : BForm) : Poly :=
  ∑ p : Tuple, monomial (exponent p) (f p.1.1 p.1.2*g p.2.1 p.2.2)

set_option maxRecDepth 4096 in
theorem product_quartic (f g : BForm) : bi f*bi g=quartic f g := by
  unfold bi quartic
  rw [Fintype.sum_prod_type (f:=fun p:Tuple=>monomial (exponent p) (f p.1.1 p.1.2*g p.2.1 p.2.2))]
  rw [Finset.sum_mul_sum]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  rw [monomial_mul_monomial]
  congr 1
  unfold exponent
  abel

def readout (p : Poly) : ℂ := p.coeff target

theorem actual_coefficient (f g : BForm) :
    readout (bi f*bi g)=∑ p∈orderSet,f p.1.1 p.1.2*g p.2.1 p.2.2 := by
  unfold readout
  rw [product_quartic]
  unfold quartic orderSet
  rw [MvPolynomial.coeff_sum,Finset.sum_filter]
  simp only [MvPolynomial.coeff_monomial]
  apply sum_congr rfl
  intro p _
  by_cases H:distinct p
  · simp [H,((exponent_iff p).mpr H).symm]
  · have N:exponent p≠target:=fun E=>H (exponent_iff p |>.mp E)
    simp [H,N,Ne.symm N]

def channel (f g : BForm) (i j k l : Fin 4) : ℂ :=
  (f i j+f j i)*(g k l+g l k)+(f k l+f l k)*(g i j+g j i)

theorem three_channels (f g : BForm) :
    readout (bi f*bi g)=channel f g 0 1 2 3+channel f g 0 2 1 3+
      channel f g 0 3 1 2 := by
  rw [actual_coefficient,orders,explicitOrders]
  simp [channel]
  ring

theorem readout_add (a b : Poly) : readout (a+b)=readout a+readout b := by
  unfold readout;simp
theorem readout_sub (a b : Poly) : readout (a-b)=readout a-readout b := by
  unfold readout;simp
theorem readout_scale (c : ℂ) (a : Poly) : readout (C c*a)=c*readout a := by
  unfold readout;rw [coeff_C_mul]

/-- Real field components are complexified only for the plane-wave
polarizations. Inner contractions here remain bilinear. -/
def linearSource (x : Fin 4→ℂ) : Poly :=
  ∑ i,monomial (single i 1) (x i)
def gram {d : ℕ} (v : Fin 4→Fin d→ℂ) : BForm :=
  fun i j=>∑ a,v i a*v j a

def weighted (f : BForm) (c d : Fin 4→ℂ) : BForm :=
  fun i j=>c i*d j*f i j

theorem gram_symm {d : ℕ} (v : Fin 4→Fin d→ℂ) (i j : Fin 4) : gram v i j=gram v j i := by
  unfold gram;apply sum_congr rfl;intro a _;ring

theorem actual_field_bilinear {d : ℕ} (v : Fin 4→Fin d→ℂ) (c w : Fin 4→ℂ) :
    bi (weighted (gram v) c w)=
      ∑ a,linearSource (fun i=>c i*v i a)*linearSource (fun j=>w j*v j a) := by
  unfold bi weighted gram linearSource
  calc
    _=∑ i:Fin 4,∑j:Fin 4,∑a:Fin d,
      monomial (single i 1+single j 1) (c i*w j*(v i a*v j a)) := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.mul_sum,map_sum]
    _=∑ i:Fin 4,∑a:Fin d,∑j:Fin 4,
      monomial (single i 1+single j 1) (c i*w j*(v i a*v j a)) := by
      apply sum_congr rfl;intro i _
      rw [Finset.sum_comm]
    _=∑ a:Fin d,∑i:Fin 4,∑j:Fin 4,
      monomial (single i 1+single j 1) (c i*w j*(v i a*v j a)) := by rw [Finset.sum_comm]
    _=_ := by
      simp only [Finset.sum_mul_sum,monomial_mul_monomial]
      apply sum_congr rfl;intro a _
      apply sum_congr rfl;intro i _
      apply sum_congr rfl;intro j _
      congr 1
      ring

end AdS5CFT4.Perturbative.NearBMN
#print axioms AdS5CFT4.Perturbative.NearBMN.three_channels
#print axioms AdS5CFT4.Perturbative.NearBMN.actual_field_bilinear
