import AdS5CFT4.Perturbative.MirrorZhukovskyReadout
import Mathlib.Topology.Order.IntermediateValue

/-! Global real mirror rapidity coordinate of the actual lower-half
sheet: u(v) is strictly monotone and onto, including v=0 and both
large-momentum tails. No restriction to an asymptotic root sample. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MirrorZhukovsky
open Real Set
open MagnonRep.Mirror (massRadius radius_pos radius_square)
set_option backward.isDefEq.respectTransparency false

theorem u_square {G:ℝ}(H:0<G){Q:ℕ}(J:0<Q)(v:ℝ):
    uSpec G Q v^2=v^2/G^2+4*v^2/((Q:ℝ)^2+v^2):=by
  have R:massRadius Q v≠0:=(radius_pos J v).ne'
  unfold uSpec
  rw [div_pow,mul_pow,mul_pow,Real.cosh_sq,h_sinh]
  calc
    _=v^2/G^2+4*v^2/massRadius Q v^2:=by field_simp [H.ne',R] <;>ring
    _=_:=by rw [radius_square]

theorem radius_even(Q:ℕ)(v:ℝ):massRadius Q (-v)=massRadius Q v:=by
  unfold massRadius
  rw [neg_sq]

theorem u_odd(G:ℝ)(Q:ℕ)(v:ℝ):uSpec G Q (-v)= -uSpec G Q v:=by
  unfold uSpec h
  rw [radius_even]
  ring

theorem u_zero(G:ℝ)(Q:ℕ):uSpec G Q 0=0:=by simp [uSpec]

theorem u_nonneg {G:ℝ}{Q:ℕ}(J:0<Q){v:ℝ}(V:0≤v):0≤uSpec G Q v:=by
  unfold uSpec
  positivity [radius_pos J v,Real.cosh_pos (h G Q v)]

theorem u_pos {G:ℝ}{Q:ℕ}(J:0<Q){v:ℝ}(V:0<v):0<uSpec G Q v:=by
  unfold uSpec
  positivity [radius_pos J v,Real.cosh_pos (h G Q v)]

theorem u_cont(G:ℝ){Q:ℕ}(J:0<Q):Continuous (uSpec G Q):=by
  have R:Continuous (massRadius Q):=by unfold massRadius;fun_prop
  have A:Continuous (h G Q):=Real.continuous_arsinh.comp (R.div_const (2*G))
  unfold uSpec
  exact (((Real.continuous_cosh.comp A).const_mul 2).mul continuous_id).div R
    (fun v=>(radius_pos J v).ne')

theorem u_strict_nonneg {G:ℝ}(H:0<G){Q:ℕ}(J:0<Q):
    StrictMonoOn (uSpec G Q) (Ici 0):=by
  intro p P q _ E
  have P0:0≤p:=P
  have Q0:0<q:=P0.trans_lt E
  have N:0<(Q:ℝ):=by exact_mod_cast J
  have A:p^2<q^2:=by nlinarith [mul_pos (sub_pos.mpr E) (show 0<p+q by linarith)]
  have B:p^2/((Q:ℝ)^2+p^2)≤q^2/((Q:ℝ)^2+q^2):=by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg N.le N.le,mul_nonneg (sq_nonneg (Q:ℝ)) (sub_nonneg.mpr A.le)]
  have C:p^2/G^2<q^2/G^2:=div_lt_div_of_pos_right A (by positivity)
  have T:uSpec G Q p^2<uSpec G Q q^2:=by
    rw [u_square H J,u_square H J]
    simp only [mul_div_assoc]
    exact add_lt_add_of_lt_of_le C (mul_le_mul_of_nonneg_left B (by norm_num))
  by_contra! F
  exact (not_le.mpr T) (pow_le_pow_left₀ (u_nonneg J Q0.le) F 2)

theorem u_strict {G:ℝ}(H:0<G){Q:ℕ}(J:0<Q):StrictMono (uSpec G Q):=by
  intro p q E
  by_cases P:0≤p
  · exact u_strict_nonneg H J P (P.trans E.le) E
  · have P':p<0:=lt_of_not_ge P
    by_cases R:q≤0
    · have A:=u_strict_nonneg H J (show 0≤-q by linarith) (show 0≤-p by linarith)
        (show -q < -p by linarith)
      rw [u_odd,u_odd] at A
      linarith
    · have R':0<q:=lt_of_not_ge R
      have A:=u_pos (G:=G) J (show 0< -p by linarith)
      rw [u_odd] at A
      linarith [u_pos (G:=G) J R']

theorem u_ge {G:ℝ}(H:0<G){Q:ℕ}(J:0<Q){v:ℝ}(V:0≤v):v/G≤uSpec G Q v:=by
  by_contra! E
  have D:uSpec G Q v^2<(v/G)^2:=by
    exact pow_lt_pow_left₀ E (u_nonneg J V) (by norm_num)
  rw [u_square H J,div_pow] at D
  have P:0≤4*v^2/((Q:ℝ)^2+v^2):=by positivity
  linarith

theorem u_surj {G:ℝ}(H:0<G){Q:ℕ}(J:0<Q):Function.Surjective (uSpec G Q):=by
  have V:∀z:ℝ,0≤z→∃v,uSpec G Q v=z:=by
    intro z Z
    have P:0≤G*z:=mul_nonneg H.le Z
    have E:z≤uSpec G Q (G*z):=calc
      z=(G*z)/G:=by field_simp [H.ne']
      _≤_:=u_ge H J P
    have F:ContinuousOn (uSpec G Q) (Icc 0 (G*z)):=(u_cont G J).continuousOn
    have Z1:uSpec G Q 0≤z:=(u_zero G Q).le.trans Z
    have ZZ:z∈Icc (uSpec G Q 0) (uSpec G Q (G*z)):=⟨Z1,E⟩
    have T:Icc (uSpec G Q 0) (uSpec G Q (G*z))⊆uSpec G Q '' Icc 0 (G*z):=intermediate_value_Icc P F
    obtain ⟨v,_,A⟩:=T ZZ
    exact ⟨v,A⟩
  intro z
  by_cases E:0≤z
  · exact V z E
  · obtain ⟨v,A⟩:=V (-z) (by linarith [lt_of_not_ge E])
    exact ⟨-v,by rw [u_odd,A,neg_neg]⟩

theorem u_bijective {G:ℝ}(H:0<G){Q:ℕ}(J:0<Q):
    Function.Bijective (uSpec G Q):=⟨(u_strict H J).injective,u_surj H J⟩

#print axioms u_bijective
end AdS5CFT4.Perturbative.MirrorZhukovsky
