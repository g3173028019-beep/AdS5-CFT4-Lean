import AdS5CFT4.Protected.MixedQuadraticWickFour
import AdS5CFT4.Protected.SO6TwentyLongSourceMoments

noncomputable section
namespace AdS5CFT4.Protected.MixedQuadraticWick
open Finset MvPolynomial
open AdS5CFT4.Protected.TwentyKSource
open AdS5CFT4.Protected.TwentyKSource.Long

def Hweight(m:ℕ)(e:Fin 6×Fin m):ℂ:=if e.1=0 then 1 else if e.1=1 then -1 else 0
lemma Htrace(m:ℕ):trace (Hweight m)=0:=by
 unfold trace;rw [Fintype.sum_prod_type]
 norm_num [Hweight,Fin.sum_univ_six,sum_const,nsmul_eq_mul]
lemma Hpair(m:ℕ):pair (Hweight m) (Hweight m)=2*(m:ℂ):=by
 unfold pair;rw [Fintype.sum_prod_type]
 norm_num [Hweight,Fin.sum_univ_six,sum_const,nsmul_eq_mul] <;>ring

def HHKK(m:ℕ)(g:ℕ→ℂ):ℂ:=raw (Hweight m) (Hweight m) g
theorem true_HHKK(m:ℕ)(g:ℕ→ℂ):HHKK m g=
 48*(m:ℂ)^2*(g 1*g 11)^2+32*(m:ℂ)*((g 1*g 11)*(g 2*g 7)+(g 1*g 11)*(g 3*g 6)+(g 2*g 7)*(g 3*g 6)):=by
 unfold HHKK
 rw [actual_weighted_four,Htrace,Hpair]
 simp only [Fintype.card_prod,Fintype.card_fin]
 push_cast;ring

theorem actual_separated{m:ℕ}(M : 0 < m)(g:ℕ→ℂ)(P : g 1 * g 11 ≠ (0 : ℂ)):
 HHKK m g/(48*(m:ℂ)^2*(g 1*g 11)^2)=
 1+2/(3*(m:ℂ))*((g 2*g 7)/(g 1*g 11)+(g 3*g 6)/(g 1*g 11)+((g 2*g 7)/(g 1*g 11))*((g 3*g 6)/(g 1*g 11))):=by
 rw [true_HHKK]
 field_simp [Nat.cast_ne_zero.mpr M.ne',P,left_ne_zero_of_mul P,right_ne_zero_of_mul P] <;>ring

theorem actual_position_ratios{m:ℕ}(M : 0 < m)(g:ℕ→ℂ)(P : g 1 * g 11 ≠ (0 : ℂ))(U V:ℂ)
 (A:(g 2*g 7)/(g 1*g 11)=U)(B:(g 3*g 6)/(g 1*g 11)=U/V):
 HHKK m g/(48*(m:ℂ)^2*(g 1*g 11)^2)=1+2/(3*(m:ℂ))*(U+U/V+U^2/V):=by
 rw [actual_separated M g P,A,B]
 ring

/-- K×H clusters (H₁,K₃) and (H₂,K₄), no internal contractions. -/
def closeEdge : ℕ → ℂ
  | 1 => 1
  | 3 => 1
  | 6 => 1
  | 11 => 1
  | _ => 0
lemma crossed_raw(m:ℕ):HHKK m closeEdge=16*(m:ℂ)*(3*(m:ℂ)+2):=by rw [true_HHKK];norm_num [closeEdge];ring

variable {ι a:Type*}[Fintype ι][DecidableEq ι][Fintype a][DecidableEq a]
theorem actual_crossed_source(hA:Adj ι):
 HHKK (Fintype.card ι) closeEdge=Gaussian.inner (sourceC (ι:=ι) 0 1) (sourceC 0 1):=by
 rw [crossed_raw,measured_CC hA 0 1 (by decide)]
theorem actual_crossed_normalization(hA:Adj ι)(D:0<Fintype.card ι):
 HHKK (Fintype.card ι) closeEdge/(Gaussian.inner (K:P ι) K*Gaussian.inner (H (ι:=ι) 0 1) (H 0 1))=1+2/(3*(Fintype.card ι:ℂ)):=by
 rw [actual_crossed_source hA,measured_CC hA 0 1 (by decide),Knorm,Hnorm 0 1 (by decide)]
 field_simp [Nat.cast_ne_zero.mpr D.ne'] <;>ring

/-- Original raw H₂ spectral moments, normalized by actual external
Gaussian two-point norms; original source rows and kinetic conventions
remain earlier historical physical inputs. -/
theorem actual_crossed_moments(N:ℕ)(n:2≤N)(hA:Adj ι)(hD:(Fintype.card ι:ℂ)=d (N:ℂ))(Z:ZFields a ι)(G:PairFacts (N:ℂ) Z):
 Gaussian.inner cs (rawImage N Z)/(Gaussian.inner (K:P ι) K*Gaussian.inner (H (ι:=ι) 0 1) (H 0 1))=12*(N:ℂ)*(d (N:ℂ)+2)/d (N:ℂ) ∧
 Gaussian.inner (rawImage N Z) (rawImage N Z)/(Gaussian.inner (K:P ι) K*Gaussian.inner (H (ι:=ι) 0 1) (H 0 1))=48*(N:ℂ)^2*(3*d (N:ℂ)+16)/d (N:ℂ):=by
 have J:2≤(N:ℝ):=by exact_mod_cast n
 have D:(N:ℝ)^2-1≠0:=by nlinarith
 have C:d (N:ℂ)≠0:=by unfold d;exact_mod_cast D
 obtain ⟨M1,M2⟩:=measured_image_moments N (by omega) hA hD Z G
 rw [M1,M2,Knorm,Hnorm 0 1 (by decide),hD]
 constructor <;>field_simp [C] <;>ring

#print axioms true_HHKK
#print axioms actual_position_ratios
#print axioms actual_crossed_source
#print axioms actual_crossed_normalization
#print axioms actual_crossed_moments
end AdS5CFT4.Protected.MixedQuadraticWick
