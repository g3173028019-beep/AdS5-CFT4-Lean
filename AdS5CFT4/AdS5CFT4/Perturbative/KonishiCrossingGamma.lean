import AdS5CFT4.Perturbative.FFBubbleProperTime

/-! Strong-coupling selected nonprotected extremal pole:
Minahan–Pereira arXiv:1410.4746v3 (1.2)–(1.6), (3.1)–(3.2).
Set the leading string crossover lambda=J^4 with J>1 and
e=2J−Delta. Their flat-space vertex (including compact constant
mode overlap and Witten unit two-point normalization) is a
physical approximation input. We evaluate its actual Gamma
factor before the crossing; no extremal pole is assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.KonishiCrossing
open Real Filter Set
open scoped Topology

def gc (N : ℝ) := π*sqrt π/N
def ap (J : ℝ) := 1/J^2
def scalarGround := 1/(π*sqrt π)
def vertex (J N e : ℝ) := (gc N)^3*(ap J)^2*(J+(2*J-e)/2)^4/16
def cubic (J N e : ℝ) :=
  8*π/((gc N)^2*ap J)*vertex J N e*scalarGround

theorem cubic_actual {J N : ℝ} (hj : 1<J) (hn : 0<N) (e : ℝ) :
    cubic J N e=π*(2*J-e/2)^4/(2*N*J^2) := by
  have H : J≠0 := by linarith
  have P : 0<π*sqrt π := by positivity [pi_pos]
  unfold cubic vertex scalarGround gc ap
  field_simp [H,hn.ne',P.ne'] <;>ring

theorem cubic_crossing {J N : ℝ} (hj : 1<J) (hn : 0<N) :
    cubic J N 0=8*π*J^2/N := by
  rw [cubic_actual hj hn]
  field_simp [hn.ne',show J≠0 by linarith] <;>ring

theorem cubic_cont {J N : ℝ} (hj : 1<J) (hn : 0<N) :
    Continuous (cubic J N) := by
  change Continuous (fun e=>cubic J N e)
  simp_rw [cubic_actual hj hn]
  fun_prop

/-- This is Eq.(1.2), with alpha1=alpha2=J−e/2,
alpha3=e/2 and Sigma=2J−e/2. -/
def cW (J N e : ℝ) :=
  sqrt ((J-1)*(J-1)*(2*J-e-1))/(4*sqrt 2*π)*
  (Gamma (J-e/2)^2*Gamma (e/2)*Gamma (2*J-e/2-2)/
    (Gamma J^2*Gamma (2*J-e)))*cubic J N e

def regular (J N e : ℝ) :=
  sqrt ((J-1)*(J-1)*(2*J-e-1))/(4*sqrt 2*π)*
  (Gamma (J-e/2)^2*(2*Gamma (1+e/2))*Gamma (2*J-e/2-2)/
    (Gamma J^2*Gamma (2*J-e)))*cubic J N e

theorem pole_removed (J N e : ℝ) (E : e≠0) :
    e*cW J N e=regular J N e := by
  unfold cW regular
  rw [show 1+e/2=e/2+1 by ring,Gamma_add_one (div_ne_zero E (by norm_num))]
  ring

private theorem gamma_comp (f:ℝ→ℝ) (H:ContinuousAt f 0) (P:0<f 0) :
    ContinuousAt (fun e=>Gamma (f e)) 0 :=
  (MinimalFF.Gamma_cont_pos P).comp H

theorem regular_cont {J N : ℝ} (hj : 1<J) (hn : 0<N) :
    ContinuousAt (regular J N) 0 := by
  have A:=gamma_comp (fun e=>J-e/2) (by fun_prop) (by linarith)
  have B:=gamma_comp (fun e=>1+e/2) (by fun_prop) (by norm_num)
  have C:=gamma_comp (fun e=>2*J-e/2-2) (by fun_prop) (by linarith)
  have D:=gamma_comp (fun e=>2*J-e) (by fun_prop) (by linarith)
  have P:Continuous (fun e:ℝ=>(J-1)*(J-1)*(2*J-e-1)):=by fun_prop
  have H1:ContinuousAt (fun e:ℝ=>sqrt ((J-1)*(J-1)*(2*J-e-1))/(4*sqrt 2*π)) 0 :=
    (Real.continuous_sqrt.comp P).continuousAt.div_const _
  have H2:ContinuousAt (fun e:ℝ=>Gamma J^2*Gamma (2*J-e)) 0:=continuousAt_const.mul D
  have H0 : Gamma J^2*Gamma (2*J-0)≠0:=mul_ne_zero
     (pow_ne_zero _ (Gamma_pos_of_pos (by linarith : 0<J)).ne')
     (Gamma_pos_of_pos (by linarith : 0<2*J-0)).ne'
  have H3:ContinuousAt (fun e:ℝ=>Gamma (J-e/2)^2*(2*Gamma (1+e/2))*Gamma (2*J-e/2-2)/
    (Gamma J^2*Gamma (2*J-e))) 0:=(((A.pow 2).mul (B.const_mul 2)).mul C).div H2 H0
  exact (H1.mul H3).mul (cubic_cont hj hn).continuousAt

theorem exact_residue_coefficient {J N : ℝ} (hj : 1<J) (hn : 0<N) :
    regular J N 0=sqrt 2*J^2/(N*sqrt (2*J-1)) := by
  have H:0<J-1:=by linarith
  have K:0<2*J-1:=by linarith
  have P:0<2*J-2:=by linarith
  have D:Gamma (2*J)=(2*J-1)*(2*J-2)*Gamma (2*J-2):=by
    rw [show 2*J=2*J-1+1 by ring,Gamma_add_one K.ne',
      show 2*J-1=2*J-2+1 by ring,Gamma_add_one P.ne']
    ring
  unfold regular
  rw [cubic_crossing hj hn]
  simp only [zero_div,sub_zero,add_zero,Gamma_one,mul_one]
  rw [D]
  rw [Real.sqrt_mul (mul_nonneg H.le H.le),←pow_two,Real.sqrt_sq H.le]
  have GJ:Gamma J≠0:=(Gamma_pos_of_pos (by linarith : 0<J)).ne'
  have G2:Gamma (2*J-2)≠0:=(Gamma_pos_of_pos P).ne'
  have S:=Real.sq_sqrt (show 0≤(2:ℝ) by norm_num)
  have T:=Real.sq_sqrt K.le
  have A:2*J-1=(sqrt (2*J-1))^2:=T.symm
  calc
    _ = sqrt (2*J-1)*2*J^2/(sqrt 2*N*(2*J-1)) := by
      field_simp [GJ,G2,K.ne',P.ne',hn.ne',pi_ne_zero,
        (Real.sqrt_pos.2 (by norm_num:0<(2:ℝ))).ne',H.ne'] <;>ring
    _ = _ := by
      rw [show sqrt 2*N*(2*J-1)=sqrt 2*N*(sqrt (2*J-1))^2 by rw [T]]
      field_simp [hn.ne',(Real.sqrt_pos.2 K).ne',
        (Real.sqrt_pos.2 (by norm_num:0<(2:ℝ))).ne']
      ring_nf
      rw [S] <;> ring

theorem true_extremal_residue {J N : ℝ} (hj : 1<J) (hn : 0<N) :
    Tendsto (fun e=>e*cW J N e) (𝓝[>] (0:ℝ)) (𝓝 (sqrt 2*J^2/(N*sqrt (2*J-1)))) := by
  have H: Tendsto (regular J N) (𝓝 0) (𝓝 (regular J N 0)):=(regular_cont hj hn).tendsto
  rw [exact_residue_coefficient hj hn] at H
  apply (H.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (pole_removed J N e (show 0<e from he).ne').symm

#print axioms cubic_crossing
#print axioms true_extremal_residue
end AdS5CFT4.Perturbative.KonishiCrossing
