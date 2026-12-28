import AdS5CFT4.Localization.CuspLaurentContour
/-! A constructive Laurent spanning argument for the selected
localization-invariant polynomials. In place of assuming a
finite Laurent Gram basis, use the actual recurrence
z^{k+1}=(X/g)z^k+z^{k−1} on the compact contour. A degree-L
monic Gram polynomial orthogonal to every lower X^d hence
annihilates the whole prior Laurent window −L<k≤L.
The complex bilinear orthogonality of X-polynomials is respected. -/
noncomputable section
open Complex MeasureTheory Polynomial Finset Set
namespace AdS5CFT4.Localization.CuspLaurent
open SchurGas

lemma read_int(g a:ℝ)(k:ℤ)(p:Polynomial ℂ):
    Integrable (fun u↦char k u*density g a u*p.eval (variableX g u)) circle:=by
  have C:Continuous (fun u↦char k u*density g a u*p.eval (variableX g u)):=by
    unfold density variableX minusWave wave
    fun_prop
  unfold circle
  exact IntegrableOn.mono_set (C.continuousOn.integrableOn_compact isCompact_Icc) Ioc_subset_Icc_self
lemma char_recurrence(k:ℤ)(g u:ℝ)(G:g≠0):
    char (k+1) u=(g:ℂ)⁻¹*variableX g u*char k u+char (k-1) u:=by
  rw [char_add,show k-1=k+(-1) by ring,char_add,variableX,minusWave]
  field_simp [Complex.ofReal_ne_zero.mpr G]
  ring
theorem read_recurrence{g:ℝ}(G:g≠0)(a:ℝ)(k:ℤ)(p:Polynomial ℂ):
    read g a (k+1) p=(g:ℂ)⁻¹*read g a k (p*X)+read g a (k-1) p:=by
  unfold read
  have E(u:ℝ):char (k+1) u*density g a u*p.eval (variableX g u)=
      (g:ℂ)⁻¹*(char k u*density g a u*(p*X).eval (variableX g u))+
      char (k-1) u*density g a u*p.eval (variableX g u):=by
    rw [char_recurrence k g u G,eval_mul,eval_X]
    ring
  simp_rw [E]
  rw [integral_add ((read_int g a k (p*X)).const_mul _) (read_int g a (k-1) p),integral_const_mul]

def readQ(g a:ℝ)(p:Polynomial ℂ)(k:ℤ)(d:ℕ):ℂ:=read g a k (p*X^d)
lemma readQ_rec{g:ℝ}(G:g≠0)(a:ℝ)(p:Polynomial ℂ)(k:ℤ)(d:ℕ):
    readQ g a p (k+1) d=(g:ℂ)⁻¹*readQ g a p k (d+1)+readQ g a p (k-1) d:=by
  unfold readQ
  rw [read_recurrence G,show p*X^d*X=p*X^(d+1) by rw [pow_succ,mul_assoc]]
lemma readQ_one(g a:ℝ)(p:Polynomial ℂ)(d:ℕ):readQ g a p 1 d=0:=odd_orthogonality g a _
theorem positive_window{g:ℝ}(G:g≠0)(a:ℝ)(p:Polynomial ℂ)(L:ℕ)
    (O:∀d<L,readQ g a p 0 d=0):
    ∀k d:ℕ,d+(k-1)<L → readQ g a p (k:ℤ) d=0:=by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k IH=>
      intro d D
      rcases k with _|k
      · exact O d (by omega)
      · rcases k with _|k
        · exact readQ_one g a p d
        · have H:=readQ_rec G a p ((k:ℤ)+1) d
          rw [show (k:ℤ)+1+1=(↑(k+2):ℤ) by push_cast;ring,show (k:ℤ)+1=↑(k+1) by push_cast;ring,
              show (↑(k+1):ℤ)-1=(k:ℤ) by push_cast;ring] at H
          rw [IH (k+1) (by omega) (d+1) (by omega),IH k (by omega) d (by omega),mul_zero,zero_add] at H
          exact H
theorem negative_window{g:ℝ}(G:g≠0)(a:ℝ)(p:Polynomial ℂ)(L:ℕ)
    (O:∀d<L,readQ g a p 0 d=0):
    ∀k d:ℕ,d+k<L → readQ g a p (-(k:ℤ)) d=0:=by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k IH=>
      intro d D
      rcases k with _|k
      · exact O d (by omega)
      · rcases k with _|k
        · have H:=readQ_rec G a p 0 d
          rw [zero_add,readQ_one,O (d+1) (by omega),mul_zero,zero_add,zero_sub] at H
          exact H.symm
        · have H:=readQ_rec G a p (-((k:ℤ)+1)) d
          rw [show -((k:ℤ)+1)+1= -(k:ℤ) by ring,show -((k:ℤ)+1)= -(↑(k+1):ℤ) by push_cast;ring,
              show -(↑(k+1):ℤ)-1= -(↑(k+2):ℤ) by push_cast;ring] at H
          rw [IH k (by omega) d (by omega),IH (k+1) (by omega) (d+1) (by omega),mul_zero,zero_add] at H
          exact H.symm
theorem actual_localization_window{g:ℝ}(G:g≠0)(a:ℝ)(p:Polynomial ℂ)(L:ℕ)
    (O:∀d<L,read g a 0 (p*X^d)=0){k:ℤ}(lo:-(L:ℤ)<k)(hi:k≤L):read g a k p=0:=by
  have H:readQ g a p k 0=read g a k p:=by simp [readQ]
  rw [←H]
  by_cases K:0≤k
  · have E:((k.toNat:ℕ):ℤ)=k:=Int.toNat_of_nonneg K
    simpa only [E] using positive_window G a p L O k.toNat 0 (by omega)
  · have E:(((-k).toNat:ℕ):ℤ)=-k:=Int.toNat_of_nonneg (by omega)
    simpa only [E,neg_neg] using negative_window G a p L O (-k).toNat 0 (by omega)
#print axioms read_recurrence
#print axioms actual_localization_window
end AdS5CFT4.Localization.CuspLaurent
