import AdS5CFT4.Protected.RS5ActualKernelJets
import AdS5CFT4.Protected.RS5EuclideanConnection
import AdS5CFT4.SUSY.SchurIIBDilatinoMass

/-! Generic true spin-1/2 Euclidean nonlocal Dirichlet wave at unit
radius. It uses the actual previously checked slash and coordinate
jet machinery, but not the RS vector connection or a spin-3/2
source projector. n=Δ+1/2, m=−s(n−5/2), where s=±1 is the
radial source chirality. Both selected dilatino towers follow. -/
noncomputable section
namespace AdS5CFT4.Protected.Dilatino
open AdS5CFT4.SUSY.SchurKK AdS5CFT4.Protected.RS5 Matrix Finset
open scoped BigOperators
def Delta(n:ℕ):ℝ:=(n:ℝ)-1/2
def density(n:ℕ)(Y:R5):ℝ:=Y 0^(Delta n)/q Y^n
def hgrad(n:ℕ)(X:I→ℂ)(h:ℂ)(b:I):ℂ:=h*(((n:ℂ)-1/2)*de b 0/X 0-2*(n:ℂ)*X b/Q X)
def spinKernel(n:ℕ)(Y:R5)(w:V):V:=(density n Y:ℂ) • (S (CX Y) *ᵥw)
def spinOrdinary(n:ℕ)(X:I→ℂ)(h:ℂ)(w:V)(b:I):V:=hgrad n X h b • (S X *ᵥw)+h • (Γ b *ᵥw)
lemma density_deriv(n:ℕ)(hn:0<n)(Y:R5)(hz:0<Y 0)(b:I):
 HasDerivAt (fun t=>density n (shift Y b t)) (density n Y*(Delta n*δ b 0/Y 0-2*(n:ℝ)*Y b/q Y)) 0:=by
  have H:HasDerivAt (fun t=>(shift Y b t 0)^(Delta n)) _ 0:=(coord_deriv Y b 0).rpow_const (p:=Delta n) (Or.inl (by simpa [shift_zero] using hz.ne'))
  have J:=H.div ((q_jet Y b).pow n) (by simpa only [Pi.pow_apply,shift_zero] using pow_ne_zero n (q_positive Y hz).ne')
  unfold density
  convert J using 1
  simp only [Pi.pow_apply,shift_zero]
  have E:n-1+1=n:=Nat.sub_add_cancel (by omega)
  have K:q Y^n=q Y^(n-1)*q Y:=by rw [←pow_succ,E]
  rw [Real.rpow_sub_one hz.ne']
  simp only [K]
  have Z:= (q_positive Y hz).ne'
  field_simp [Z,hz.ne',pow_ne_zero _ Z] <;>ring
lemma density_complex_deriv(n:ℕ)(hn:0<n)(Y:R5)(hz:0<Y 0)(b:I):
 HasDerivAt (fun t=>(density n (shift Y b t):ℂ)) (hgrad n (CX Y) (density n Y:ℂ) b) 0:=by
  have H:=(density_deriv n hn Y hz b).ofReal_comp
  have E:((δ b 0:ℝ):ℂ)=de b 0:=by unfold δ de;split_ifs <;>norm_num
  simpa only [hgrad,CX,Delta,q_real,←E,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_ofNat,Complex.ofReal_one] using H
lemma slash_vector_jet(Y:R5)(w:V)(b:I)(j:Spin):HasDerivAt (fun t=>(S (CX (shift Y b t)) *ᵥw) j) ((Γ b *ᵥw) j) 0:=by
  simp only [Matrix.mulVec,dotProduct];apply HasDerivAt.fun_sum;intro k hk;exact (slash_entry_jet Y b j k).mul_const _
lemma actual_spin_jet(n:ℕ)(hn:0<n)(Y:R5)(hz:0<Y 0)(w:V)(b:I)(j:Spin):
 HasDerivAt (fun t=>spinKernel n (shift Y b t) w j) (spinOrdinary n (CX Y) (density n Y:ℂ) w b j) 0:=by
  have H:=(density_complex_deriv n hn Y hz b).fun_mul (slash_vector_jet Y w b j)
  convert H using 1
  · funext t;rfl
  · simp only [spinOrdinary,shift_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
lemma hgrad_cliff(n:ℕ)(X:I→ℂ)(h:ℂ)(v:V):
    (∑b:I,Γ b *ᵥ(hgrad n X h b • v))=
       (h*((n:ℂ)-1/2)/X 0) • (Γ 0 *ᵥv)-(2*(n:ℂ)*h/Q X) • (S X *ᵥv):=by
  unfold hgrad
  simp_rw [Matrix.mulVec_smul,mul_sub,sub_smul,sum_sub_distrib]
  have E:(∑b:I,(h*(((n:ℂ)-1/2)*de b 0/X 0)) • (Γ b *ᵥv))=(h*((n:ℂ)-1/2)/X 0) • (Γ 0 *ᵥv):=by
    rw [sum_eq_single 0]
    · simp only [de,ite_true,mul_one]
      exact congrArg (fun z:ℂ=>z • (Γ 0 *ᵥv)) (by ring)
    · intro b hb H;simp [de,H]
    · simp
  have F:(∑b:I,(h*(2*(n:ℂ)*X b/Q X)) • (Γ b *ᵥv))=(2*(n:ℂ)*h/Q X) • (S X *ᵥv):=by
    rw [slash_apply]
    simp_rw [show ∀b:I,h*(2*(n:ℂ)*X b/Q X)=(2*(n:ℂ)*h/Q X)*X b from fun b=>by ring,←smul_smul,←smul_sum]
  rw [E,F,show h*((n:ℂ)-1/2)/X 0=(h*(n:ℂ)-h*(1/2))/X 0 by ring]
lemma true_flat_cliff(n:ℕ)(X:I→ℂ)(h:ℂ)(w:V)(hQ:Q X≠0):
    (∑b:I,Γ b *ᵥspinOrdinary n X h w b)=
    (h*((n:ℂ)-1/2)/X 0) • (Γ 0 *ᵥ(S X *ᵥw))+((5-2*(n:ℂ))*h) • w:=by
  unfold spinOrdinary
  simp_rw [Matrix.mulVec_add,sum_add_distrib]
  rw [hgrad_cliff,slash_square_apply]
  simp_rw [Matrix.mulVec_smul,←smul_sum]
  have E:(∑b:I,Γ b *ᵥ(Γ b *ᵥw))=(5:ℂ) • w:=by
    simp_rw [Matrix.mulVec_mulVec,gamma_square,Matrix.one_mulVec]
    simp [←Nat.cast_smul_eq_nsmul ℂ]
  rw [E];simp only [smul_smul]
  rw [div_mul_cancel₀ _ hQ];module
lemma true_spin_row(n:ℕ)(X:I→ℂ)(h:ℂ)(w:V)(s:ℂ)(hs:Γ 0 *ᵥw=s • w)(hZ:X 0≠0)(hQ:Q X≠0):
    X 0 • (∑b:I,Γ b *ᵥspinOrdinary n X h w b)-(2:ℂ) • (Γ 0 *ᵥ(h • (S X *ᵥw)))+
      (s*((n:ℂ)-5/2)) • (h • (S X *ᵥw))=0:=by
  rw [true_flat_cliff n X h w hQ]
  simp only [Matrix.mulVec_smul,smul_add,smul_smul]
  have E:X 0*(h*((n:ℂ)-1/2)/X 0)=h*((n:ℂ)-1/2):=by field_simp [hZ] <;>ring
  rw [E,slash_move,hs,Matrix.mulVec_smul]
  simp only [smul_sub,smul_smul];module
def actualSpinP(n:ℕ)(Y:R5)(w:V)(b:I):V:=fun j=>deriv (fun t=>spinKernel n (shift Y b t) w j) 0
def actualSpinConnection(n:ℕ)(Y:R5)(w:V)(b:I):V:=(Y 0:ℂ) • (actualSpinP n Y w b+spinConn (Y 0) b *ᵥspinKernel n Y w)
def originalDirac(n:ℕ)(m:ℂ)(Y:R5)(w:V):V:=(∑b:I,Γ b *ᵥactualSpinConnection n Y w b)-m • spinKernel n Y w
lemma actual_spin_P(n:ℕ)(hn:0<n)(Y:R5)(hz:0<Y 0)(w:V)(b:I):
    actualSpinP n Y w b=spinOrdinary n (CX Y) (density n Y:ℂ) w b:=by
  funext j;exact (actual_spin_jet n hn Y hz w b j).deriv
/-- The original covariant physical spinor equation, not a scalarized
mass relation. Independent selected IIB mass input supplied below. -/
theorem physical_dirac(n:ℕ)(hn:0<n)(Y:R5)(hz:0<Y 0)(w:V)(s:ℂ)(hs:Γ 0 *ᵥw=s • w):
    originalDirac n (-s*((n:ℂ)-5/2)) Y w=0:=by
  unfold originalDirac actualSpinConnection
  simp_rw [Matrix.mulVec_smul,Matrix.mulVec_add,←smul_sum,sum_add_distrib,Matrix.mulVec_mulVec,←Matrix.sum_mulVec,spin_dirac hz]
  have Z:(Y 0:ℂ)≠0:=by exact_mod_cast hz.ne'
  rw [Matrix.smul_mulVec]
  simp_rw [actual_spin_P n hn Y hz w]
  simp only [smul_add,smul_smul,neg_mul,neg_smul,sub_neg_eq_add]
  have E:(Y 0:ℂ)*(-2/(Y 0:ℂ))= -2:=by field_simp [Z]
  rw [E]
  unfold spinKernel
  convert true_spin_row n (CX Y) (density n Y:ℂ) w s hs Z (q_nonzero Y hz) using 1
  · simp only [CX];module
/-- Actual original IIB light mass (+k+3/2), with negative source
chirality; no mixing with the independently distinct gravitino tower. -/
theorem light_nonlocal(k:ℕ)(Y:R5)(hz:0<Y 0)(w:V)(hs:Γ 0 *ᵥw= -w):
    originalDirac (k+4) ((k:ℂ)+3/2) Y w=0:=by
  have E:=physical_dirac (k+4) (by omega) Y hz w (-1) (by simpa using hs)
  have F: -(-1:ℂ)*((k+4:ℕ)-5/2:ℂ)=(k:ℂ)+3/2:=by push_cast;ring
  rw [F] at E;exact E
theorem heavy_nonlocal(k:ℕ)(Y:R5)(hz:0<Y 0)(w:V)(hs:Γ 0 *ᵥw=w):
    originalDirac (k+6) (-((k:ℂ)+7/2)) Y w=0:=by
  have E:=physical_dirac (k+6) (by omega) Y hz w 1 (by simpa using hs)
  have F:-(1:ℂ)*((k+6:ℕ)-5/2:ℂ)=-((k:ℂ)+7/2):=by push_cast;ring
  rw [F] at E;exact E
theorem true_light_IIB_mass(k:ℕ){L:ℝ}(hL:0<L)(Y:R5)(hz:0<Y 0)(w:V)(hs:Γ 0 *ᵥw= -w):
    originalDirac (k+4) ((AdS5CFT4.SUSY.IIBSpin.lightMass k L*L:ℝ):ℂ) Y w=0:=by
  rw [AdS5CFT4.SUSY.IIBSpin.lightMass,div_mul_cancel₀ _ hL.ne']
  push_cast;exact light_nonlocal k Y hz w hs
theorem true_heavy_IIB_mass(k:ℕ){L:ℝ}(hL:0<L)(Y:R5)(hz:0<Y 0)(w:V)(hs:Γ 0 *ᵥw=w):
    originalDirac (k+6) ((AdS5CFT4.SUSY.IIBSpin.heavyMass k L*L:ℝ):ℂ) Y w=0:=by
  rw [AdS5CFT4.SUSY.IIBSpin.heavyMass,div_mul_cancel₀ _ hL.ne']
  push_cast;exact heavy_nonlocal k Y hz w hs
#print axioms true_light_IIB_mass
#print axioms true_heavy_IIB_mass
#print axioms actual_spin_jet
#print axioms true_spin_row
#print axioms light_nonlocal
#print axioms heavy_nonlocal
end AdS5CFT4.Protected.Dilatino
