/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Stereographically expressed Joukowski map from the closed disk.
Its double boundary identification and its full spherical image are
checked directly in the actual complex and real coordinates. -/
@[expose] public section
noncomputable section
namespace JoukowskiDisk
open Set Topology Complex
open scoped ComplexConjugate

abbrev ClosedDisk (r : ℝ) := {z : ℂ // ‖z‖≤r}

abbrev RoundBase := {p : ℂ×ℝ // Complex.normSq p.1+p.2^2=1}

def projectiveDen (u v : ℂ) := Complex.normSq u+Complex.normSq v
theorem projectiveDen_pos {u v : ℂ} (h : u≠0 ∨ v≠0) : 0<projectiveDen u v := by
  dsimp [projectiveDen]
  rcases h with h|h
  · linarith [Complex.normSq_pos.mpr h,Complex.normSq_nonneg v]
  · linarith [Complex.normSq_pos.mpr h,Complex.normSq_nonneg u]

def sphereCoordinate (u v : ℂ) (h : u≠0 ∨ v≠0) : RoundBase :=
  ⟨(2*u*conj v/(projectiveDen u v:ℂ),(Complex.normSq u-Complex.normSq v)/projectiveDen u v),by
    have dn := (projectiveDen_pos h).ne'
    change Complex.normSq (2*u*conj v/(projectiveDen u v:ℂ))+((Complex.normSq u-Complex.normSq v)/projectiveDen u v)^2=1
    rw [Complex.normSq_div,Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_conj,Complex.normSq_ofReal]
    norm_num [Complex.normSq_ofNat]
    change 4*Complex.normSq u*Complex.normSq v/(projectiveDen u v*projectiveDen u v)+((Complex.normSq u-Complex.normSq v)/projectiveDen u v)^2=1
    field_simp [dn];unfold projectiveDen;ring⟩

def northBase : RoundBase := ⟨(0,1),by simp⟩
def chartSouth (p : RoundBase) : ℂ := p.val.1/(1-p.val.2:ℂ)

theorem proj_north (u v : ℂ) (h : u≠0 ∨ v≠0) :
    sphereCoordinate u v h=northBase ↔ v=0 := by
  have dn := (projectiveDen_pos h).ne'
  constructor
  · intro e
    have z := congrArg (fun s : RoundBase => s.val.2) e
    change (Complex.normSq u-Complex.normSq v)/projectiveDen u v=1 at z
    rw [div_eq_iff dn,one_mul] at z
    exact Complex.normSq_eq_zero.mp (by unfold projectiveDen at z;linarith)
  · intro e;subst v
    apply Subtype.ext;apply Prod.ext
    · simp [sphereCoordinate,northBase]
    · change (Complex.normSq u-Complex.normSq 0)/projectiveDen u 0=1
      simpa [projectiveDen] using div_self dn

theorem chart_sphere {u v : ℂ} (h : v≠0) : chartSouth (sphereCoordinate u v (Or.inr h))=u/v := by
  have dn : (projectiveDen u v:ℂ)≠0 := by exact_mod_cast (projectiveDen_pos (Or.inr h : u≠0 ∨ v≠0)).ne'
  have vn : (Complex.normSq v:ℂ)≠0 := by exact_mod_cast (Complex.normSq_pos.mpr h).ne'
  have e : 1-((Complex.normSq u-Complex.normSq v)/projectiveDen u v:ℝ)=2*Complex.normSq v/projectiveDen u v := by
    field_simp [(projectiveDen_pos (Or.inr h : u≠0 ∨ v≠0)).ne'];unfold projectiveDen;ring
  have ec : 1-(((Complex.normSq u-Complex.normSq v)/projectiveDen u v:ℝ):ℂ)=2*(Complex.normSq v:ℂ)/(projectiveDen u v:ℂ) := by exact_mod_cast e
  change (2*u*conj v/(projectiveDen u v:ℂ))/(1-(((Complex.normSq u-Complex.normSq v)/projectiveDen u v:ℝ):ℂ))=u/v
  rw [ec,div_div_div_cancel_right₀ dn,←Complex.mul_conj]
  field_simp [h]

def jouk (z : ℂ) := z+z⁻¹

def joukSphere (z : ℂ) : RoundBase := sphereCoordinate (z^2+1) z (by by_cases e : z=0 <;> simp [e])

theorem jouk_chart {z : ℂ} (h : z≠0) : chartSouth (joukSphere z)=jouk z := by
  rw [joukSphere,chart_sphere h,jouk]
  field_simp [h]

theorem jouk_eq {z w : ℂ} (nz : z≠0) (nw : w≠0) :
    jouk z=jouk w ↔ z=w ∨ z*w=1 := by
  unfold jouk
  constructor
  · intro e
    have t : (z-w)*(z*w-1)=0 := by field_simp [nz,nw] at e;linear_combination e
    simpa [sub_eq_zero] using mul_eq_zero.mp t
  · rintro (rfl|h)
    · rfl
    · field_simp [nz,nw]
      linear_combination (z-w)*h

theorem jouk_surjective (w : ℂ) : ∃ z : ℂ,z≠0 ∧ ‖z‖≤1 ∧ jouk z=w := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (w^2-4) (show 0<(2:ℕ) by decide)
  let z := (w+a)/2
  let v := (w-a)/2
  have id : z*v=1 := by dsimp [z,v];linear_combination -ha/4
  have nz : z≠0 := by rintro e;rw [e,zero_mul] at id;exact zero_ne_one id
  have nv : v≠0 := by rintro e;rw [e,mul_zero] at id;exact zero_ne_one id
  have inv : z⁻¹=v := by rw [←mul_right_inj' nz,mul_inv_cancel₀ nz,id]
  have val : jouk z=w := by rw [jouk,inv];dsimp [z,v];ring
  by_cases small : ‖z‖≤1
  · exact ⟨z,nz,small,val⟩
  · have h : ‖z‖*‖v‖=1 := by simpa [norm_mul] using congrArg norm id
    refine ⟨v,nv,?_,((jouk_eq nv nz).mpr (Or.inr ((mul_comm v z).trans id))).trans val⟩
    by_contra! big
    have t := one_lt_mul_of_lt_of_le (lt_of_not_ge small) big.le
    linarith

end JoukowskiDisk
