/-
  EL TEOREMA DE LA IGNORANCIA FÉRTIL
  Comprobación formal en Lean 4 (versión 4.33.0). Acompaña al texto de Sergio Álvarez Cano, versión 6.2.
  Escrita por Claude (Anthropic) por encargo del autor. No usa ninguna biblioteca externa.

  Para repetirla:  lean IgnoranciaFertil.lean
  Si todo está demostrado, solo imprime la lista final de axiomas. Un hueco aparecería como «sorryAx».

  El enunciado principal es `ignorancia_fertil`, al final.

  Dónde está cada resultado del texto
    Proposición 1 ................ Asignacion.proposicion1, _tamaños, _medias, _individual
    Teorema 1 .................... Asignacion.teorema1_conservacion, _cota, _frontera; teorema1_alcanzable
    Lema 1 ....................... lema1, lema1_asignacion
    Teorema 2 .................... teorema2_media (1), _subcritico y _limite (2), _critico (3),
                                   _supercritico y _profundidad (4), _ley, _ley_interfaces, _varianza
                                   y _varianza_limite (5), _margen (7)
    Corolario 1 .................. corolario1
    Teorema 2 bis ................ teorema2bis_reserva (1), _media_de_los_peores, _cotas y _scarf (2),
                                   _capacidad y pi_crece_con_lambda (3); carga_media_total, carga_si_falla_todo
    Proposición 2 ................ proposicion2_forma, _monotona, _converge
    Teorema 3 .................... Asignacion.teorema3
    Proposiciones 4 y 5 .......... proposicion4_entrada, _histeresis; proposicion5_sin_humanos, _estacionario, _autonoma
    Teorema 4 .................... Espacio.teorema4_regulacion (1), _rectificacion (2), _techo, _caudal y _mensajes (3),
                                   Asignacion.teorema4_presupuesto y _tamaños (4), Espacio.teorema4_limite (5)
    Corolario 2 .................. Espacio.corolario2; contraejemplo (la redacción anterior a la 6.1 era falsa)
    Proposición 6 y canon ........ proposicion6, _unico, _proporcional; canon

  Qué se supone
    Los números forman un cuerpo ordenado cualquiera; los reales son uno. Donde hace falta un paso al límite se pide además la
    propiedad arquimediana (`hArq`). Del logaritmo solo se pide lo que dice `EsLog`: que convierta productos en sumas y que no
    pase de su tangente en 1. En la biblioteca Mathlib son `Real.log_mul` y `Real.log_le_sub_one_of_pos`.
    Las entropías se definen sobre espacios de probabilidad finitos.

  Qué queda fuera
    Tres resultados clásicos que el texto cita: la cola asintótica del punto 6 del teorema 2, el límite 1/2 del punto 7 (teorema
    central del límite) y la fórmula de Kendall de la proposición 3. También la dinámica de entradas y retiradas de las
    proposiciones 4 y 5, y la integral de la que sale la pérdida proporcional de la proposición 6.
-/
open Lean.Grind
set_option linter.unusedSectionVars false

/- Sumas finitas en un cuerpo ordenado -/
namespace Ignorancia
attribute [instance] Semiring.natCast

section
variable {α : Type} [Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [OrderedRing α]
variable {ι κ : Type}

/-- Suma de `f` sobre los elementos de una lista. -/
def suma (l : List ι) (f : ι → α) : α :=
  match l with
  | [] => 0
  | a :: l => f a + suma l f

/-- Vale 1 si se cumple y 0 si no: sirve para contar. -/
def ind (b : Bool) : α := if b then 1 else 0

@[simp] theorem suma_nil (f : ι → α) : suma [] f = 0 := rfl
@[simp] theorem suma_cons (a : ι) (l : List ι) (f : ι → α) : suma (a :: l) f = f a + suma l f := rfl

theorem suma_congr {l : List ι} {f g : ι → α} (h : ∀ a ∈ l, f a = g a) : suma l f = suma l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [suma_cons, suma_cons, h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem suma_le {l : List ι} {f g : ι → α} (h : ∀ a ∈ l, f a ≤ g a) : suma l f ≤ suma l g := by
  induction l with
  | nil => simp only [suma_nil]; grind
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    simp only [suma_cons]; grind

theorem suma_add (l : List ι) (f g : ι → α) : suma l (fun a => f a + g a) = suma l f + suma l g := by
  induction l with
  | nil => simp only [suma_nil]; grind
  | cons a l ih => simp only [suma_cons, ih]; grind

theorem suma_mul (l : List ι) (c : α) (f : ι → α) : suma l (fun a => c * f a) = c * suma l f := by
  induction l with
  | nil => simp only [suma_nil]; grind
  | cons a l ih => simp only [suma_cons, ih]; grind

theorem suma_mul_der (l : List ι) (c : α) (f : ι → α) : suma l (fun a => f a * c) = suma l f * c := by
  induction l with
  | nil => simp only [suma_nil]; grind
  | cons a l ih => simp only [suma_cons, ih]; grind

theorem suma_sub (l : List ι) (f g : ι → α) : suma l (fun a => f a - g a) = suma l f - suma l g := by
  induction l with
  | nil => simp only [suma_nil]; grind
  | cons a l ih => simp only [suma_cons, ih]; grind

theorem suma_cero (l : List ι) : suma l (fun _ => (0 : α)) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [suma_cons, ih]; grind

theorem suma_nonneg {l : List ι} {f : ι → α} (h : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ suma l f := by
  have := suma_le (l := l) (f := fun _ => (0 : α)) (g := f) h
  rw [suma_cero] at this; exact this

theorem suma_const (l : List ι) (c : α) : suma l (fun _ => c) = (l.length : α) * c := by
  induction l with
  | nil => simp only [suma_nil, List.length_nil, Semiring.natCast_zero]; grind
  | cons a l ih => simp only [suma_cons, ih, List.length_cons, Semiring.natCast_succ]; grind

/-- Contar por filas o por columnas da lo mismo. -/
theorem suma_comm (l : List ι) (m : List κ) (f : ι → κ → α) :
    suma l (fun a => suma m (fun b => f a b)) = suma m (fun b => suma l (fun a => f a b)) := by
  induction l with
  | nil => simp only [suma_nil]; exact (suma_cero m).symm
  | cons a l ih => simp only [suma_cons, ih]; exact (suma_add m _ _).symm

theorem ind_nonneg (b : Bool) : (0 : α) ≤ ind b := by
  cases b <;> simp only [ind] <;> grind

theorem ind_le_uno (b : Bool) : (ind b : α) ≤ 1 := by
  cases b <;> simp only [ind] <;> grind

theorem le_suma_de_mem {l : List ι} {f : ι → α} (h : ∀ a ∈ l, 0 ≤ f a) {x : ι} (hx : x ∈ l) : f x ≤ suma l f := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    simp only [suma_cons]
    have h0 : 0 ≤ suma l f := suma_nonneg (fun b hb => h b (by simp [hb]))
    have ha := h a (by simp)
    cases List.mem_cons.mp hx with
    | inl e => subst e; grind
    | inr e => have := ih (fun b hb => h b (by simp [hb])) e; grind

theorem div_le_de {a b c : α} (hc : 0 < c) (h : a ≤ b * c) : a / c ≤ b := by
  have h1 : a / c * c = a := by grind
  have h2 : a / c * c ≤ b * c := by rw [h1]; exact h
  exact (Field.IsOrdered.mul_le_mul_iff_of_pos_right hc).mp h2

theorem le_div_de {a b c : α} (hc : 0 < c) (h : a * c ≤ b) : a ≤ b / c := by
  have h1 : b / c * c = b := by grind
  have h2 : a * c ≤ b / c * c := by rw [h1]; exact h
  exact (Field.IsOrdered.mul_le_mul_iff_of_pos_right hc).mp h2
end
end Ignorancia

/-
  Secciones 3, 4 y 7: proposición 1, teorema 1 y teorema 3,
  y el punto 4 del teorema 4.
-/

namespace Ignorancia
section
variable {α : Type} [Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [OrderedRing α]

/-- Una asignación: N personas, K saberes, qué posee cada cual y qué usa a través de interfaces. -/
structure Asignacion (P S : Type) where
  personas : List P
  saberes : List S
  posee : P → S → Bool
  usa : P → S → Bool

namespace Asignacion
variable {P S : Type} (A : Asignacion P S)

/-- N, el número de personas. -/
def N : α := (A.personas.length : α)
/-- K, el número de saberes en uso. -/
def K : α := (A.saberes.length : α)
/-- s(p): cuántos saberes posee p. -/
def s (p : P) : α := suma A.saberes (fun j => ind (A.posee p j))
/-- u(p): cuántos usa. -/
def u (p : P) : α := suma A.saberes (fun j => ind (A.usa p j))
/-- r(j): cuántas personas poseen j. -/
def r (j : S) : α := suma A.personas (fun p => ind (A.posee p j))

/-- (V1) Presupuesto. -/
def V1 (ι k : α) : Prop := ∀ p ∈ A.personas, A.s p + ι * A.u p ≤ k
/-- (V2) Redundancia. -/
def V2 (ρ : α) : Prop := ∀ j ∈ A.saberes, ρ ≤ A.r j
/-- `insumo j i`: el saber j necesita el insumo i. `requerido p i`: i es insumo de algo que p posee. -/
def requerido (insumo : S → S → Bool) (p : P) (i : S) : Bool :=
  A.saberes.any (fun j => A.posee p j && insumo j i)
/-- La frontera ∂S(p): insumos de lo que p posee que p no posee. -/
def frontera (insumo : S → S → Bool) (p : P) (i : S) : Bool :=
  A.requerido insumo p i && !(A.posee p i)
/-- |∂S(p)|. -/
def b (insumo : S → S → Bool) (p : P) : α := suma A.saberes (fun i => ind (A.frontera insumo p i))
/-- (V3) Cierre: los insumos de lo que se posee se poseen o se usan. -/
def V3 (insumo : S → S → Bool) : Prop :=
  ∀ p ∈ A.personas, ∀ j ∈ A.saberes, A.posee p j = true → ∀ i ∈ A.saberes, insumo j i = true →
    A.posee p i = true ∨ A.usa p i = true
/-- (V4) Consumo: cada persona usa al menos c saberes que no son insumos de lo que posee. -/
def V4 (insumo : S → S → Bool) (c : α) : Prop :=
  ∀ p ∈ A.personas, c ≤ suma A.saberes (fun i => ind (A.usa p i && !(A.requerido insumo p i)))

/-- Proposición 1: contar por personas o por saberes da lo mismo. -/
theorem proposicion1 : suma A.personas (fun p => (A.s p : α)) = suma A.saberes (fun j => A.r j) :=
  suma_comm A.personas A.saberes (fun p j => ind (A.posee p j))

/-- Proposición 1, en medias: s/K = r/N. -/
theorem proposicion1_medias :
    (suma A.personas (fun p => (A.s p : α)) / A.N) / A.K
      = (suma A.saberes (fun j => (A.r j : α)) / A.K) / A.N := by
  rw [proposicion1]; grind

/-- Proposición 1 con saberes de tamaño desigual: Σ s(p) = Σ |j|·r(j), con s(p) la suma de los tamaños que posee p. -/
theorem proposicion1_tamaños (tam : S → α) :
    suma A.personas (fun p => suma A.saberes (fun j => tam j * ind (A.posee p j))) = suma A.saberes (fun j => tam j * A.r j) := by
  rw [suma_comm]; apply suma_congr; intro j _; rw [suma_mul]; rfl

theorem s_nonneg (p : P) : (0 : α) ≤ A.s p := suma_nonneg (fun _ _ => ind_nonneg _)
theorem u_nonneg (p : P) : (0 : α) ≤ A.u p := suma_nonneg (fun _ _ => ind_nonneg _)
theorem r_nonneg (j : S) : (0 : α) ≤ A.r j := suma_nonneg (fun _ _ => ind_nonneg _)

/-- Proposición 1, cota individual: nadie posee más de k/K. -/
theorem proposicion1_individual {ι k : α} (hι : 0 ≤ ι) (hK : 0 < (A.K : α)) (h1 : A.V1 ι k)
    (p : P) (hp : p ∈ A.personas) : A.s p / A.K ≤ k / A.K := by
  have h := h1 p hp
  have hu : 0 ≤ ι * A.u p := OrderedRing.mul_nonneg hι (A.u_nonneg p)
  apply div_le_de hK
  have : k / A.K * A.K = k := by grind
  rw [this]; grind

/-- Suma del presupuesto sobre todas las personas. -/
theorem suma_presupuesto {ι k : α} (h1 : A.V1 ι k) :
    suma A.personas (fun p => (A.s p : α)) + ι * suma A.personas (fun p => A.u p) ≤ A.N * k := by
  have h := suma_le (l := A.personas) (f := fun p => A.s p + ι * A.u p) (g := fun _ => k) h1
  rw [suma_add, suma_mul, suma_const] at h
  exact h

/-- Teorema 1, punto 1 (conservación): N·k = r·K + ι·N·u + N·h con holgura h ≥ 0; r, u y h son medias. -/
theorem teorema1_conservacion {ι k : α} (hN : (A.N : α) ≠ 0) (hK : (A.K : α) ≠ 0) (h1 : A.V1 ι k) :
    let h : P → α := fun p => k - A.s p - ι * A.u p
    A.N * k = (suma A.saberes (fun j => A.r j) / A.K) * A.K
              + ι * A.N * (suma A.personas (fun p => A.u p) / A.N)
              + A.N * (suma A.personas h / A.N)
    ∧ ∀ p ∈ A.personas, 0 ≤ h p := by
  intro h
  constructor
  · have e : suma A.personas h = A.N * k - suma A.personas (fun p => (A.s p : α)) - ι * suma A.personas (fun p => A.u p) := by
      show suma A.personas (fun p => k - A.s p - ι * A.u p) = _
      rw [suma_sub, suma_sub, suma_const, suma_mul]; rfl
    rw [e, ← A.proposicion1]; grind
  · intro p hp
    have := h1 p hp
    show 0 ≤ k - A.s p - ι * A.u p
    grind

/-- ρ·K no supera el total de saber poseído. -/
theorem redundancia_total {ρ : α} (h2 : A.V2 ρ) : ρ * A.K ≤ suma A.personas (fun p => A.s p) := by
  rw [proposicion1]
  have h := suma_le (l := A.saberes) (f := fun _ => ρ) (g := fun j => A.r j) h2
  rw [suma_const] at h
  have : ρ * A.K = (A.saberes.length : α) * ρ := by unfold K; grind
  rw [this]; exact h

/-- Teorema 1, punto 2 (cota general): ρ·K ≤ N·(k − ι·u). -/
theorem teorema1_cota {ι k ρ : α} (hN : (A.N : α) ≠ 0) (h1 : A.V1 ι k) (h2 : A.V2 ρ) :
    ρ * A.K ≤ A.N * (k - ι * (suma A.personas (fun p => A.u p) / A.N)) := by
  have a := A.suma_presupuesto h1
  have b := A.redundancia_total h2
  have e : A.N * (k - ι * (suma A.personas (fun p => A.u p) / A.N))
      = A.N * k - ι * suma A.personas (fun p => A.u p) := by grind
  rw [e]; grind

/-- Por (V3) y (V4), toda persona cumple u(p) ≥ |∂S(p)| + c. -/
theorem uso_minimo {insumo : S → S → Bool} {c : α} (h3 : A.V3 insumo) (h4 : A.V4 insumo c)
    (p : P) (hp : p ∈ A.personas) : A.b insumo p + c ≤ A.u p := by
  have h := h4 p hp
  have hh : suma A.saberes (fun i => (ind (A.frontera insumo p i) : α) + ind (A.usa p i && !(A.requerido insumo p i)))
      ≤ A.u p := by
    apply suma_le
    intro i hi
    have key : A.frontera insumo p i = true → A.usa p i = true := by
      intro hf
      simp only [frontera, requerido, Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true'] at hf
      obtain ⟨⟨j, hj, hpj, hji⟩, hn⟩ := hf
      cases h3 p hp j hj hpj i hi hji with
      | inl h => rw [h] at hn; cases hn
      | inr h => exact h
    cases hr : A.requerido insumo p i <;> cases hs : A.posee p i <;> cases hu : A.usa p i <;>
      simp only [frontera, hr, hs, hu, ind] at * <;> simp at * <;> grind
  rw [suma_add] at hh
  have : A.b insumo p + c ≤ A.b insumo p + suma A.saberes (fun i => ind (A.usa p i && !(A.requerido insumo p i))) := by grind
  unfold b at *
  grind

/-- Teorema 1, punto 3 (cota con frontera): K ≤ (N/ρ)·(k − ι·c)/(1 + ι·φ),
    con φ = Σ|∂S(p)| / Σ s(p), la frontera media de la asignación. -/
theorem teorema1_frontera {ι k ρ c φ : α} {insumo : S → S → Bool}
    (hι : 0 ≤ ι) (hρ : 0 < ρ) (hφ0 : 0 ≤ φ)
    (hφ : suma A.personas (fun p => A.b insumo p) = φ * suma A.personas (fun p => A.s p))
    (h1 : A.V1 ι k) (h2 : A.V2 ρ) (h3 : A.V3 insumo) (h4 : A.V4 insumo c) :
    A.K ≤ (A.N / ρ) * ((k - ι * c) / (1 + ι * φ)) := by
  have a := A.suma_presupuesto h1
  have b' := A.redundancia_total h2
  have hu : suma A.personas (fun p => A.b insumo p + c) ≤ suma A.personas (fun p => A.u p) :=
    suma_le (fun p hp => A.uso_minimo h3 h4 p hp)
  rw [suma_add, suma_const, hφ] at hu
  have hN : (A.personas.length : α) = A.N := rfl
  rw [hN] at hu
  have hu' := OrderedRing.mul_le_mul_of_nonneg_left hu hι
  have hpos : 0 < 1 + ι * φ := by
    have := OrderedRing.mul_nonneg hι hφ0; grind
  have t : suma A.personas (fun p => (A.s p : α)) * (1 + ι * φ) ≤ A.N * (k - ι * c) := by grind
  have t2 := OrderedRing.mul_le_mul_of_nonneg_right b' (show 0 ≤ 1 + ι * φ by grind)
  have t3 : ρ * A.K * (1 + ι * φ) ≤ A.N * (k - ι * c) := by grind
  have hq : 0 < ρ * (1 + ι * φ) := OrderedRing.mul_pos hρ hpos
  have e : (A.N / ρ) * ((k - ι * c) / (1 + ι * φ)) = (A.N * (k - ι * c)) / (ρ * (1 + ι * φ)) := by
    have : ρ ≠ 0 := by grind
    have : 1 + ι * φ ≠ 0 := by grind
    grind
  rw [e]
  apply le_div_de hq
  grind

/-- Teorema 3 (cobertura): sea χ la fracción de saberes con al menos ρ poseedores humanos.
    Entonces χ ≤ N·(k − ι·u)/(ρ·K) ≤ N·k/(ρ·K), y χ ≤ 1. No supone (V2): vale con o sin máquinas. -/
theorem teorema3 {ι k ρ : α} (hι : 0 ≤ ι) (hρ : 0 < ρ) (hN : 0 < (A.N : α)) (hK : 0 < (A.K : α)) (h1 : A.V1 ι k)
    (cubierto : S → Bool) (hc : ∀ j ∈ A.saberes, cubierto j = true → ρ ≤ A.r j) :
    let χ : α := suma A.saberes (fun j => ind (cubierto j)) / A.K
    let ū : α := suma A.personas (fun p => A.u p) / A.N
    χ ≤ A.N * (k - ι * ū) / (ρ * A.K) ∧ A.N * (k - ι * ū) / (ρ * A.K) ≤ A.N * k / (ρ * A.K) ∧ χ ≤ 1 := by
  intro χ ū
  have hq : 0 < ρ * A.K := OrderedRing.mul_pos hρ hK
  have a := A.suma_presupuesto h1
  have hU : 0 ≤ suma A.personas (fun p => (A.u p : α)) := suma_nonneg (fun p _ => A.u_nonneg p)
  have hιU := OrderedRing.mul_nonneg hι hU
  have c1 : ρ * suma A.saberes (fun j => (ind (cubierto j) : α)) ≤ suma A.saberes (fun j => A.r j) := by
    rw [← suma_mul]
    apply suma_le
    intro j hj
    have hr := A.r_nonneg (α := α) j
    cases h : cubierto j with
    | false => simp only [ind]; grind
    | true => have := hc j hj h; simp only [ind]; grind
  rw [← proposicion1] at c1
  have e1 : A.N * (k - ι * ū) = A.N * k - ι * suma A.personas (fun p => A.u p) := by
    show A.N * (k - ι * (suma A.personas (fun p => A.u p) / A.N)) = _
    have : (A.N : α) ≠ 0 := by grind
    grind
  have hKn : (A.K : α) ≠ 0 := by grind
  have hρn : ρ ≠ 0 := by grind
  refine ⟨?_, ?_, ?_⟩
  · apply le_div_de hq
    have : χ * (ρ * A.K) = ρ * suma A.saberes (fun j => (ind (cubierto j) : α)) := by
      show suma A.saberes (fun j => ind (cubierto j)) / A.K * (ρ * A.K) = _
      grind
    rw [this, e1]; grind
  · apply div_le_de hq
    have : A.N * k / (ρ * A.K) * (ρ * A.K) = A.N * k := by grind
    rw [this, e1]; grind
  · apply div_le_de hK
    have := suma_le (l := A.saberes) (f := fun j => (ind (cubierto j) : α)) (g := fun _ => 1) (fun j _ => ind_le_uno _)
    rw [suma_const] at this
    unfold K; grind

/-- Los dominios en los que alguien ve más allá de la interfaz no pasan del total de saberes poseídos. -/
theorem dominios_vistos {Δ : Type} [DecidableEq Δ]
    (dominios : List Δ) (hnd : dominios.Nodup) (abre : S → Δ) (visto : Δ → Bool)
    (hP : ∀ δ ∈ dominios, visto δ = true → ∃ p ∈ A.personas, ∃ j ∈ A.saberes, A.posee p j = true ∧ abre j = δ) :
    suma dominios (fun δ => (ind (visto δ) : α)) ≤ suma A.personas (fun p => A.s p) := by
  have h0 : ∀ (p : P) (j : S) (δ : Δ), (0 : α) ≤ ind (A.posee p j) * ind (decide (abre j = δ)) :=
    fun _ _ _ => OrderedRing.mul_nonneg (ind_nonneg _) (ind_nonneg _)
  have paso1 : suma dominios (fun δ => (ind (visto δ) : α))
      ≤ suma dominios (fun δ => suma A.personas (fun p => suma A.saberes (fun j => ind (A.posee p j) * ind (decide (abre j = δ))))) := by
    apply suma_le
    intro δ hδ
    cases hv : visto δ with
    | false =>
      simp only [ind]
      exact suma_nonneg (fun p _ => suma_nonneg (fun j _ => h0 p j δ))
    | true =>
      obtain ⟨p, hp, j, hj, hpj, hab⟩ := hP δ hδ hv
      have m1 := le_suma_de_mem (l := A.saberes) (f := fun j => (ind (A.posee p j) * ind (decide (abre j = δ)) : α))
        (fun j _ => h0 p j δ) hj
      have m2 := le_suma_de_mem (l := A.personas)
        (f := fun p => suma A.saberes (fun j => (ind (A.posee p j) * ind (decide (abre j = δ)) : α)))
        (fun p _ => suma_nonneg (fun j _ => h0 p j δ)) hp
      simp only [hpj, hab, decide_true, ind] at m1 m2 ⊢
      grind
  have uno : ∀ (l : List Δ), l.Nodup → ∀ x : Δ, suma l (fun δ => (ind (decide (x = δ)) : α)) ≤ 1 := by
    intro l
    induction l with
    | nil => intro _ x; simp only [suma_nil]; grind
    | cons d l ih =>
      intro hn x
      have hn' := List.nodup_cons.mp hn
      simp only [suma_cons]
      by_cases hx : x = d
      · have z : suma l (fun δ => (ind (decide (x = δ)) : α)) = 0 := by
          rw [← suma_cero (α := α) l]
          apply suma_congr
          intro e he
          have : ¬ x = e := by intro h; apply hn'.1; rw [← hx, h]; exact he
          simp [this, ind]
        rw [z]; simp only [hx, decide_true, ind]; grind
      · have h1 := ih hn'.2 x
        have e0 : (ind (decide (x = d)) : α) = 0 := by simp [hx, ind]
        rw [e0]; grind
  have paso2 : suma dominios (fun δ => suma A.personas (fun p => suma A.saberes (fun j => (ind (A.posee p j) * ind (decide (abre j = δ)) : α))))
      ≤ suma A.personas (fun p => A.s p) := by
    rw [suma_comm]
    apply suma_le
    intro p _
    rw [suma_comm]
    apply suma_le
    intro j _
    rw [suma_mul]
    have := OrderedRing.mul_le_mul_of_nonneg_left (uno dominios hnd (abre j)) (ind_nonneg (α := α) (A.posee p j))
    grind
  exact Std.le_trans paso1 paso2

/-- Teorema 4, punto 4: si ver más allá de la interfaz en un dominio exige poseer un saber que lo abra, y cada
    saber abre un solo dominio, los dominios en los que alguien ve más allá no pasan de N·k. -/
theorem teorema4_presupuesto {Δ : Type} [DecidableEq Δ] {ι k : α} (hι : 0 ≤ ι) (h1 : A.V1 ι k)
    (dominios : List Δ) (hnd : dominios.Nodup) (abre : S → Δ) (visto : Δ → Bool)
    (hP : ∀ δ ∈ dominios, visto δ = true → ∃ p ∈ A.personas, ∃ j ∈ A.saberes, A.posee p j = true ∧ abre j = δ) :
    suma dominios (fun δ => (ind (visto δ) : α)) ≤ A.N * k := by
  have a := A.suma_presupuesto h1
  have hU : 0 ≤ suma A.personas (fun p => (A.u p : α)) := suma_nonneg (fun p _ => A.u_nonneg p)
  have hιU := OrderedRing.mul_nonneg hι hU
  have b := A.dominios_vistos (α := α) dominios hnd abre visto hP
  grind

/-- Teorema 4, punto 4, con tamaños: si todo saber que abre un dominio mide al menos τ, caben N·k/τ dominios. -/
theorem teorema4_presupuesto_tamaños {Δ : Type} [DecidableEq Δ] {ι k τ : α} (hι : 0 ≤ ι) (hτ : 0 < τ) (tam : S → α)
    (htam : ∀ j ∈ A.saberes, τ ≤ tam j)
    (h1 : ∀ p ∈ A.personas, suma A.saberes (fun j => tam j * ind (A.posee p j)) + ι * A.u p ≤ k)
    (dominios : List Δ) (hnd : dominios.Nodup) (abre : S → Δ) (visto : Δ → Bool)
    (hP : ∀ δ ∈ dominios, visto δ = true → ∃ p ∈ A.personas, ∃ j ∈ A.saberes, A.posee p j = true ∧ abre j = δ) :
    suma dominios (fun δ => (ind (visto δ) : α)) ≤ A.N * k / τ := by
  apply le_div_de hτ
  have b := OrderedRing.mul_le_mul_of_nonneg_right (A.dominios_vistos (α := α) dominios hnd abre visto hP) (show 0 ≤ τ by grind)
  have h2 : suma A.personas (fun p => (A.s p : α) * τ) ≤ suma A.personas (fun _ => k) := by
    apply suma_le; intro p hp
    have h3 : (A.s p : α) * τ ≤ suma A.saberes (fun j => tam j * ind (A.posee p j)) := by
      unfold s; rw [← suma_mul_der]; apply suma_le; intro j hj
      have := OrderedRing.mul_le_mul_of_nonneg_right (htam j hj) (ind_nonneg (α := α) (A.posee p j)); grind
    have h4 := h1 p hp
    have h5 := OrderedRing.mul_nonneg hι (A.u_nonneg (α := α) p)
    grind
  rw [suma_mul_der, suma_const] at h2
  have : (A.N : α) = (A.personas.length : α) := rfl
  rw [this]; exact Std.le_trans b h2

end Asignacion
end
end Ignorancia

/-
  Teorema 2 (umbral de abstracción), puntos 1 a 4, y varianza del cierre.
  El cierre C(n) se construye como proceso aleatorio: cada insumo se fuga con probabilidad λ, de forma independiente.
-/

namespace Ignorancia
section
variable {α : Type} [Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [OrderedRing α]
variable {X Y : Type}

/-- Distribución finita: lista de pares (probabilidad, valor). -/
abbrev Dist (α X : Type) := List (α × X)
/-- Valor esperado de f. -/
def esp (d : Dist α X) (f : X → α) : α := suma d (fun t => t.1 * f t.2)
/-- Valor seguro. -/
def pura (x : X) : Dist α X := [(1, x)]
/-- Encadenar: se sortea x según d y después según k x. -/
def ata (d : Dist α X) (k : X → Dist α Y) : Dist α Y :=
  d.flatMap (fun t => (k t.2).map (fun v => (t.1 * v.1, v.2)))

theorem suma_append {ι : Type} (l m : List ι) (f : ι → α) : suma (l ++ m) f = suma l f + suma m f := by
  induction l with
  | nil => simp only [List.nil_append, suma_nil]; grind
  | cons a l ih => simp only [List.cons_append, suma_cons, ih]; grind

theorem suma_map {ι κ : Type} (l : List ι) (g : ι → κ) (f : κ → α) : suma (l.map g) f = suma l (fun a => f (g a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, suma_cons, ih]

@[simp] theorem esp_pura (x : X) (f : X → α) : esp (pura x) f = f x := by
  simp only [esp, pura, suma_cons, suma_nil]; grind

theorem esp_ata (d : Dist α X) (k : X → Dist α Y) (f : Y → α) : esp (ata d k) f = esp d (fun x => esp (k x) f) := by
  unfold esp ata
  induction d with
  | nil => rfl
  | cons t d ih =>
    simp only [List.flatMap_cons, suma_append, suma_map, suma_cons, ih]
    congr 1
    rw [← suma_mul]; apply suma_congr; intro a _; grind

theorem esp_add (d : Dist α X) (f g : X → α) : esp d (fun x => f x + g x) = esp d f + esp d g := by
  unfold esp; rw [← suma_add]; apply suma_congr; intro a _; grind
theorem esp_mul (d : Dist α X) (c : α) (f : X → α) : esp d (fun x => c * f x) = c * esp d f := by
  unfold esp; rw [← suma_mul]; apply suma_congr; intro a _; grind
theorem esp_const (d : Dist α X) (c : α) (h : esp d (fun _ => 1) = 1) : esp d (fun _ => c) = c := by
  have := esp_mul d c (fun _ => (1 : α)); rw [h] at this
  have e : (fun _ : X => c * 1) = (fun _ => c) := by funext _; grind
  rw [e] at this; grind

/-- Un insumo se fuga con probabilidad lam y entonces exige lo que diga d; si no, no exige nada. -/
def fuga (lam : α) (d : Dist α Nat) : Dist α Nat :=
  ata [(lam, true), (1 - lam, false)] (fun b => if b then d else pura 0)
/-- Suma de b copias independientes de d. -/
def copias : Nat → Dist α Nat → Dist α Nat
  | 0, _ => pura 0
  | b + 1, d => ata d (fun x => ata (copias b d) (fun y => pura (x + y)))
/-- El cierre C(n): el saber usado y, de forma recursiva, cada uno de sus β insumos que se fuga. -/
def cierre (lam : α) (β : Nat) : Nat → Dist α Nat
  | 0 => pura 1
  | n + 1 => ata (copias β (fuga lam (cierre lam β n))) (fun t => pura (1 + t))

def masa (d : Dist α Nat) : α := esp d (fun _ => 1)
def med (d : Dist α Nat) : α := esp d (fun x => (x : α))
def seg (d : Dist α Nat) : α := esp d (fun x => (x : α) * (x : α))
/-- Varianza. -/
def var (d : Dist α Nat) : α := seg d - med d * med d

theorem fuga_esp (lam : α) (d : Dist α Nat) (f : Nat → α) : esp (fuga lam d) f = lam * esp d f + (1 - lam) * f 0 := by
  unfold fuga; rw [esp_ata]; simp only [esp, suma_cons, suma_nil, pura, if_true]; simp; grind

theorem fuga_masa {lam : α} {d : Dist α Nat} (h : masa d = 1) : masa (fuga lam d) = 1 := by
  unfold masa at *; rw [fuga_esp, h]; grind
theorem fuga_med (lam : α) (d : Dist α Nat) : med (fuga lam d) = lam * med d := by
  unfold med; rw [fuga_esp, Semiring.natCast_zero]; grind
theorem fuga_seg (lam : α) (d : Dist α Nat) : seg (fuga lam d) = lam * seg d := by
  unfold seg; rw [fuga_esp, Semiring.natCast_zero]; grind

theorem copias_masa {d : Dist α Nat} (h : masa d = 1) (b : Nat) : masa (copias b d) = 1 := by
  induction b with
  | zero => simp [masa, copias]
  | succ b ih =>
    unfold masa at *; simp only [copias, esp_ata, esp_pura]
    rw [ih, h]

theorem copias_med {d : Dist α Nat} (h : masa d = 1) (b : Nat) : med (copias b d) = (b : α) * med d := by
  induction b with
  | zero => simp only [med, copias, esp_pura, Semiring.natCast_zero]; grind
  | succ b ih =>
    have hb := copias_masa h b
    unfold med masa at *
    simp only [copias, esp_ata, esp_pura, Semiring.natCast_add]
    have e : (fun x : Nat => esp (copias b d) (fun y => (x : α) + (y : α))) = (fun x : Nat => (x : α) + (b : α) * esp d (fun x : Nat => (x : α))) := by
      funext x; rw [esp_add, esp_const _ _ hb, ih]
    rw [e, esp_add, esp_const _ _ h, Semiring.natCast_one]; grind

theorem copias_seg {d : Dist α Nat} (h : masa d = 1) (b : Nat) :
    seg (copias b d) = (b : α) * seg d + (b : α) * ((b : α) - 1) * (med d * med d) := by
  induction b with
  | zero => simp only [seg, copias, esp_pura, Semiring.natCast_zero]; grind
  | succ b ih =>
    have hb := copias_masa h b
    have hm := copias_med h b
    unfold seg med masa at *
    simp only [copias, esp_ata, esp_pura, Semiring.natCast_add]
    have e : (fun x : Nat => esp (copias b d) (fun y => ((x : α) + (y : α)) * ((x : α) + (y : α))))
        = (fun x : Nat => (x : α) * (x : α) + ((2 * ((b : α) * esp d (fun x : Nat => (x : α)))) * (x : α)
            + ((b : α) * esp d (fun x : Nat => (x : α) * (x : α)) + (b : α) * ((b : α) - 1) * (esp d (fun x : Nat => (x : α)) * esp d (fun x : Nat => (x : α)))))) := by
      funext x
      have e1 : (fun y : Nat => ((x : α) + (y : α)) * ((x : α) + (y : α))) = (fun y : Nat => (x : α) * (x : α) + ((2 * (x : α)) * (y : α) + (y : α) * (y : α))) := by
        funext y; grind
      rw [e1, esp_add, esp_add, esp_const _ _ hb, esp_mul, hm, ih]; grind
    rw [e, esp_add, esp_add, esp_const _ _ h, esp_mul, Semiring.natCast_one]; grind

theorem cierre_masa (lam : α) (β n : Nat) : masa (cierre lam β n) = 1 := by
  induction n with
  | zero => simp [masa, cierre]
  | succ n ih =>
    have := copias_masa (fuga_masa (lam := lam) ih) β
    unfold masa at *; simp only [cierre, esp_ata, esp_pura]; exact this

theorem cierre_med_rec (lam : α) (β n : Nat) :
    med (cierre lam β (n + 1)) = 1 + (lam * (β : α)) * med (cierre lam β n) := by
  have hf := fuga_masa (lam := lam) (cierre_masa lam β n)
  have h := copias_med hf β
  have hb := copias_masa hf β
  rw [fuga_med] at h
  unfold med masa at *
  simp only [cierre, esp_ata, esp_pura, Semiring.natCast_add, Semiring.natCast_one]
  rw [esp_add, esp_const _ _ hb, h]; grind

theorem geometrica (x : α) (n : Nat) :
    suma (List.range (n + 1 + 1)) (fun l => x ^ l) = 1 + x * suma (List.range (n + 1)) (fun l => x ^ l) := by
  rw [List.range_succ_eq_map, suma_cons, suma_map, ← suma_mul, Semiring.pow_zero]
  congr 1; apply suma_congr; intro a _; rw [Nat.succ_eq_add_one, Semiring.pow_succ]; grind

/-- Teorema 2, punto 1: E[C(n)] es la suma de (λβ)^l para l de 0 a n. -/
theorem teorema2_media (lam : α) (β n : Nat) :
    med (cierre lam β n) = suma (List.range (n + 1)) (fun l => (lam * (β : α)) ^ l) := by
  induction n with
  | zero => simp only [med, cierre, esp_pura, List.range_succ, List.range_zero, List.nil_append, suma_cons, suma_nil, Semiring.pow_zero, Semiring.natCast_one]; grind
  | succ n ih => rw [cierre_med_rec, ih, geometrica]

theorem geometrica_cerrada (x : α) (n : Nat) : (1 - x) * suma (List.range (n + 1)) (fun l => x ^ l) = 1 - x ^ (n + 1) := by
  induction n with
  | zero => simp only [List.range_succ, List.range_zero, List.nil_append, suma_cons, suma_nil, Semiring.pow_zero, Semiring.pow_succ]; grind
  | succ n ih => rw [geometrica, Semiring.pow_succ x (n + 1)]; grind

theorem pow_nonneg' {x : α} (h : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; grind
  | succ n ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih h

/-- Teorema 2, punto 2: con λβ < 1 el coste medio no supera i/(1 − λβ), y lo que le falta es i·(λβ)^(n+1)/(1 − λβ). -/
theorem teorema2_subcritico {lam i : α} (β n : Nat) (hl : 0 ≤ lam) (hi : 0 ≤ i) (hx : lam * (β : α) < 1) :
    i * med (cierre lam β n) ≤ i / (1 - lam * (β : α))
    ∧ i / (1 - lam * (β : α)) - i * med (cierre lam β n) = i * (lam * (β : α)) ^ (n + 1) / (1 - lam * (β : α)) := by
  have hx0 : 0 ≤ lam * (β : α) := OrderedRing.mul_nonneg hl OrderedRing.natCast_nonneg
  have h1 := geometrica_cerrada (lam * (β : α)) n
  rw [← teorema2_media] at h1
  have hp := pow_nonneg' hx0 (n + 1)
  have hd : 0 < 1 - lam * (β : α) := by grind
  have hne : 1 - lam * (β : α) ≠ 0 := by grind
  constructor
  · apply le_div_de hd
    have h2 := OrderedRing.mul_nonneg hi hp
    have e : i * med (cierre lam β n) * (1 - lam * (β : α)) = i * ((1 - lam * (β : α)) * med (cierre lam β n)) := by grind
    rw [e, h1]; grind
  · generalize lam * (β : α) = x at *; generalize x ^ (n + 1) = y at *; generalize med (cierre lam β n) = m at *; grind

/-- Teorema 2, punto 3: con λβ = 1 el coste medio es i·(n + 1). -/
theorem teorema2_critico {lam : α} (i : α) (β n : Nat) (hx : lam * (β : α) = 1) :
    i * med (cierre lam β n) = i * ((n : α) + 1) := by
  have h : med (cierre lam β n) = (n : α) + 1 := by
    induction n with
    | zero => simp only [med, cierre, esp_pura, Semiring.natCast_one, Semiring.natCast_zero]; grind
    | succ n ih => rw [cierre_med_rec, ih, hx, Semiring.natCast_succ]; grind
  rw [h]

/-- Teorema 2, punto 4: con λβ > 1, el producto cabe en el presupuesto k solo si (λβ)^(n+1) ≤ 1 + (λβ − 1)·k/i. -/
theorem teorema2_supercritico {lam i k : α} (β n : Nat) (hi : 0 < i) (hx : 1 < lam * (β : α)) :
    i * med (cierre lam β n) ≤ k ↔ (lam * (β : α)) ^ (n + 1) ≤ 1 + (lam * (β : α) - 1) * (k / i) := by
  have h1 := geometrica_cerrada (lam * (β : α)) n
  rw [← teorema2_media] at h1
  generalize lam * (β : α) = x at *; generalize x ^ (n + 1) = y at *; generalize med (cierre lam β n) = m at *
  have hd : 0 < x - 1 := by grind
  have hin : i ≠ 0 := by grind
  have hiv : 0 < 1 / i := by have := Field.IsOrdered.inv_pos_iff.mpr hi; grind
  have e : y = 1 + (x - 1) * m := by grind
  rw [e]
  constructor
  · intro h
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left h (show 0 ≤ 1 / i by grind)
    have e1 : 1 / i * (i * m) = m := by grind
    have e2 : 1 / i * k = k / i := by grind
    rw [e1, e2] at h2
    have h3 : m ≤ k / i := h2
    have h4 := OrderedRing.mul_le_mul_of_nonneg_left h3 (show 0 ≤ x - 1 by grind)
    grind
  · intro h
    have h3 : (x - 1) * m ≤ (x - 1) * (k / i) := by grind
    have h4 := (Field.IsOrdered.mul_le_mul_iff_of_pos_left hd).mp h3
    have h5 := OrderedRing.mul_le_mul_of_nonneg_left h4 (show 0 ≤ i by grind)
    have e1 : i * (k / i) = k := by grind
    rw [e1] at h5; exact h5

/-- Varianza del cierre: recurrencia exacta en el número de niveles. -/
theorem cierre_var_rec (lam : α) (β n : Nat) :
    var (cierre lam β (n + 1)) = (lam * (β : α)) * var (cierre lam β n)
      + (lam * (β : α)) * (1 - lam) * (med (cierre lam β n) * med (cierre lam β n)) := by
  have hf := fuga_masa (lam := lam) (cierre_masa lam β n)
  have hs := copias_seg hf β
  have hm := copias_med hf β
  have hb := copias_masa hf β
  have hr := cierre_med_rec lam β n
  rw [fuga_med, fuga_seg] at hs
  rw [fuga_med] at hm
  have e : seg (cierre lam β (n + 1)) = 1 + (2 * med (copias β (fuga lam (cierre lam β n))) + seg (copias β (fuga lam (cierre lam β n)))) := by
    unfold seg med masa at *
    simp only [cierre, esp_ata, esp_pura, Semiring.natCast_add, Semiring.natCast_one]
    have e1 : (fun x : Nat => ((1 : α) + (x : α)) * (1 + (x : α))) = (fun x : Nat => 1 + (2 * (x : α) + (x : α) * (x : α))) := by funext x; grind
    rw [e1, esp_add, esp_add, esp_const _ _ hb, esp_mul]
  unfold var
  rw [e, hs, hm, hr]
  grind

/-- Teorema 2, punto 5 (varianza): con λβ < 1, la varianza del cierre no supera λβ·(1 − λ)/(1 − λβ)³ a ninguna profundidad. -/
theorem teorema2_varianza {lam : α} (β n : Nat) (hl : 0 ≤ lam) (hl1 : lam ≤ 1) (hx : lam * (β : α) < 1) :
    var (cierre lam β n) ≤ (lam * (β : α)) * (1 - lam) / ((1 - lam * (β : α)) * (1 - lam * (β : α)) * (1 - lam * (β : α))) := by
  have hx0 : 0 ≤ lam * (β : α) := OrderedRing.mul_nonneg hl OrderedRing.natCast_nonneg
  have hd : 0 < 1 - lam * (β : α) := by grind
  have hd3 := OrderedRing.mul_pos (OrderedRing.mul_pos hd hd) hd
  have hc : 0 ≤ lam * (β : α) * (1 - lam) := OrderedRing.mul_nonneg hx0 (by grind)
  -- cota de la media: (1 − x)·m ≤ 1
  have hm : ∀ n, (1 - lam * (β : α)) * med (cierre lam β n) ≤ 1 ∧ 0 ≤ med (cierre lam β n) := by
    intro n
    have h1 := geometrica_cerrada (lam * (β : α)) n
    rw [← teorema2_media] at h1
    have hp := pow_nonneg' hx0 (n + 1)
    refine ⟨by grind, ?_⟩
    rw [teorema2_media]; exact suma_nonneg (fun l _ => pow_nonneg' hx0 l)
  apply le_div_de hd3
  induction n with
  | zero =>
    have : var (cierre lam β 0) = 0 := by
      simp only [var, seg, med, cierre, esp_pura, Semiring.natCast_one]; grind
    rw [this]; grind
  | succ n ih =>
    rw [cierre_var_rec]
    obtain ⟨h1, h0⟩ := hm n
    generalize med (cierre lam β n) = m at *
    generalize var (cierre lam β n) = v at *
    generalize lam * (β : α) = x at *
    -- (1−x)²·m² ≤ 1
    have h2 : ((1 - x) * m) * ((1 - x) * m) ≤ 1 := by
      have a0 := OrderedRing.mul_nonneg (show 0 ≤ 1 - x by grind) h0
      have a1 := OrderedRing.mul_le_mul_of_nonneg_left h1 a0
      grind
    have h3 := OrderedRing.mul_le_mul_of_nonneg_left h2 (OrderedRing.mul_nonneg hc (show 0 ≤ 1 - x by grind))
    have h4 := OrderedRing.mul_le_mul_of_nonneg_left ih hx0
    grind
end
end Ignorancia

/-
  Teorema 2, punto 5: la ley del cierre. A partir de la profundidad x, Pr{C = x} ya no cambia y vale
  (1/x)·binom(βx, x − 1)·λ^(x−1)·(1 − λ)^((β−1)x+1). Con u interfaces, (u/x)·binom(βx, x − u)·λ^(x−u)·(1 − λ)^((β−1)x+u).
  La demostración cuenta por generaciones y usa solo la regla de Pascal.
-/

namespace Ignorancia

/-- Número combinatorio, por la regla de Pascal. -/
def bino : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => bino n k + bino n (k + 1)

/-- binom(n, k − 1), con valor 0 si k = 0. -/
def previo (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => bino n k

theorem bino_cero (n : Nat) : bino n 0 = 1 := by cases n <;> rfl
theorem bino_pascal (n k : Nat) : bino (n + 1) k = previo n k + bino n k := by
  cases k with
  | zero => simp [bino_cero, previo]
  | succ k => rfl

/-- (k + 1)·binom(n + 1, k + 1) = (n + 1)·binom(n, k). -/
theorem bino_absorbe (n k : Nat) : (k + 1) * bino (n + 1) (k + 1) = (n + 1) * bino n k := by
  induction n generalizing k with
  | zero => cases k with
    | zero => rfl
    | succ k => simp [bino]
  | succ n ih =>
    have h : bino (n + 1 + 1) (k + 1) = bino (n + 1) k + bino (n + 1) (k + 1) := rfl
    rw [h, Nat.mul_add, ih k]
    cases k with
    | zero => simp only [bino_cero]; omega
    | succ k =>
      have h2 : bino (n + 1) (k + 1) = bino n k + bino n (k + 1) := rfl
      have h3 : (k + 1 + 1) * bino (n + 1) (k + 1) = (k + 1) * bino (n + 1) (k + 1) + bino (n + 1) (k + 1) := by
        rw [Nat.add_mul (k + 1) 1, Nat.one_mul]
      rw [h3, ih k, h2, Nat.add_mul (n + 1) 1, Nat.one_mul, Nat.mul_add]; omega

section
variable {α : Type} [Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [OrderedRing α]
variable {X Y : Type}

theorem esp_comm (d : Dist α X) (d' : Dist α Y) (f : X → Y → α) :
    esp d (fun x => esp d' (fun y => f x y)) = esp d' (fun y => esp d (fun x => f x y)) := by
  unfold esp
  have h1 : ∀ t ∈ d, t.1 * suma d' (fun s => s.1 * f t.2 s.2) = suma d' (fun s => t.1 * (s.1 * f t.2 s.2)) := fun t _ => (suma_mul d' _ _).symm
  have h2 : ∀ s ∈ d', s.1 * suma d (fun t => t.1 * f t.2 s.2) = suma d (fun t => s.1 * (t.1 * f t.2 s.2)) := fun s _ => (suma_mul d _ _).symm
  rw [suma_congr h1, suma_congr h2, suma_comm]
  apply suma_congr; intro s _; apply suma_congr; intro t _; grind

/-- Cuántos de m insumos se fugan. -/
def fugados (lam : α) : Nat → Dist α Nat
  | 0 => pura 0
  | m + 1 => ata [(lam, 1), (1 - lam, 0)] (fun b => ata (fugados lam m) (fun j => pura (b + j)))

theorem fugados_succ (lam : α) (m : Nat) (f : Nat → α) :
    esp (fugados lam (m + 1)) f = lam * esp (fugados lam m) (fun j => f (1 + j)) + (1 - lam) * esp (fugados lam m) (fun j => f j) := by
  simp only [fugados, esp_ata, esp_pura]
  have e : (fun j => f (0 + j)) = (fun j => f j) := by funext j; rw [Nat.zero_add]
  simp only [esp, suma_cons, suma_nil] at *
  simp only [Nat.zero_add]; grind

theorem fugados_add (lam : α) (m m' : Nat) (f : Nat → α) :
    esp (fugados lam (m + m')) f = esp (fugados lam m) (fun i => esp (fugados lam m') (fun j => f (i + j))) := by
  induction m generalizing f with
  | zero => simp only [Nat.zero_add, fugados, esp_pura]
  | succ m ih =>
    have e : m + 1 + m' = (m + m') + 1 := by omega
    rw [e, fugados_succ, fugados_succ, ih, ih]
    congr 3
    funext i; congr 1; funext j; congr 1; omega

/-- Saberes manejados por generaciones: u de partida y los de los insumos que se fugan, con n niveles. -/
def progenie (lam : α) (β : Nat) : Nat → Nat → Dist α Nat
  | 0, u => pura u
  | n + 1, u => ata (fugados lam (β * u)) (fun j => ata (progenie lam β n j) (fun t => pura (u + t)))

theorem progenie_succ (lam : α) (β n u : Nat) (f : Nat → α) :
    esp (progenie lam β (n + 1) u) f = esp (fugados lam (β * u)) (fun j => esp (progenie lam β n j) (fun t => f (u + t))) := by
  simp only [progenie, esp_ata, esp_pura]

/-- Las familias de personas distintas son independientes: la de a + b es la suma de la de a y la de b. -/
theorem progenie_add (lam : α) (β n a b : Nat) (f : Nat → α) :
    esp (progenie lam β n (a + b)) f = esp (progenie lam β n a) (fun x => esp (progenie lam β n b) (fun y => f (x + y))) := by
  induction n generalizing a b f with
  | zero => simp only [progenie, esp_pura]
  | succ n ih =>
    rw [progenie_succ, progenie_succ, Nat.mul_add, fugados_add]
    congr 1; funext i
    have h1 : (fun j => esp (progenie lam β n (i + j)) (fun t => f (a + b + t)))
        = (fun j => esp (progenie lam β n i) (fun s => esp (progenie lam β n j) (fun t => f (a + s + (b + t))))) := by
      funext j; rw [ih]; congr 1; funext s; congr 1; funext t; congr 1; omega
    rw [h1, esp_comm]
    congr 1; funext s
    rw [progenie_succ]

theorem progenie_cero (lam : α) (β n : Nat) (f : Nat → α) : esp (progenie lam β n 0) f = f 0 := by
  induction n generalizing f with
  | zero => simp only [progenie, esp_pura]
  | succ n ih => rw [progenie_succ, Nat.mul_zero]; simp only [fugados, esp_pura]; rw [ih]

/-- El cierre del teorema 2 es la progenie de un solo saber. -/
theorem cierre_progenie (lam : α) (β n : Nat) (f : Nat → α) : esp (cierre lam β n) f = esp (progenie lam β n 1) f := by
  induction n generalizing f with
  | zero => simp only [cierre, progenie, esp_pura]
  | succ n ih =>
    have key : ∀ (b : Nat) (g : Nat → α), esp (copias b (fuga lam (cierre lam β n))) g
        = esp (fugados lam b) (fun j => esp (progenie lam β n j) g) := by
      intro b; induction b with
      | zero => intro g; simp only [copias, fugados, esp_pura]; rw [progenie_cero]
      | succ b ihb =>
        intro g
        simp only [copias, esp_ata, esp_pura]
        rw [fuga_esp, fugados_succ, ih]
        have e1 : (fun x => esp (copias b (fuga lam (cierre lam β n))) (fun y => g (x + y)))
            = (fun x => esp (fugados lam b) (fun j => esp (progenie lam β n j) (fun y => g (x + y)))) := by funext x; rw [ihb]
        have e2 : (fun j => esp (progenie lam β n (1 + j)) g)
            = (fun j => esp (progenie lam β n 1) (fun x => esp (progenie lam β n j) (fun y => g (x + y)))) := by funext j; rw [progenie_add]
        rw [e1, e2, esp_comm, ihb]
        congr 3; funext j; congr 1; funext y; rw [Nat.zero_add]
    rw [progenie_succ, Nat.mul_one]
    simp only [cierre, esp_ata, esp_pura]; rw [key]

/-- Lo mismo con u interfaces. -/
theorem interfaces_progenie (lam : α) (β n u : Nat) (f : Nat → α) :
    esp (copias u (cierre lam β n)) f = esp (progenie lam β n u) f := by
  induction u generalizing f with
  | zero => simp only [copias, esp_pura]; rw [progenie_cero]
  | succ u ih =>
    simp only [copias, esp_ata, esp_pura]
    rw [Nat.add_comm u 1, progenie_add, cierre_progenie]
    congr 1; funext x; rw [ih]

/-- Vale 1 en x y 0 en lo demás: su media es Pr{· = x}. -/
def es (x : Nat) : Nat → α := fun t => if t = x then 1 else 0

theorem esp_cero (d : Dist α X) : esp d (fun _ => (0 : α)) = 0 := by
  have := esp_mul d (0 : α) (fun _ => (0 : α))
  have e : (fun _ : X => (0 : α) * 0) = (fun _ => 0) := by funext _; grind
  rw [e] at this; grind

theorem progenie_menor (lam : α) (β n u x : Nat) (h : x < u) : esp (progenie lam β n u) (es x) = (0 : α) := by
  cases n with
  | zero => simp only [progenie, esp_pura, es]; simp; omega
  | succ n =>
    rw [progenie_succ]
    have : (fun j => esp (progenie lam β n j) (fun t => (es x (u + t) : α))) = (fun _ => 0) := by
      funext j
      have : (fun t => (es x (u + t) : α)) = (fun _ => 0) := by
        funext t; simp [es]; omega
      rw [this, esp_cero]
    rw [this, esp_cero]

theorem fugados_ninguno (lam : α) (m : Nat) : esp (fugados lam m) (fun j => if j = 0 then (1 : α) else 0) = (1 - lam) ^ m := by
  induction m with
  | zero => simp only [fugados, esp_pura, Semiring.pow_zero]; rfl
  | succ m ih =>
    rw [fugados_succ, ih, Semiring.pow_succ]
    have : (fun j : Nat => if 1 + j = 0 then (1 : α) else 0) = (fun _ => 0) := by
      funext j; simp
    rw [this, esp_cero]; grind

/-- Paso combinatorio: promediar la ley de la generación siguiente sobre las fugas de m insumos. -/
theorem fugados_ley (lam : α) (b d : Nat) (T : Nat → α)
    (hT : ∀ i e, i + e = d → T i = (i : α) * (bino ((b + 1) * d) e : α) * lam ^ e * (1 - lam) ^ (b * d + i))
    (hT0 : ∀ i, d < i → T i = 0) (m : Nat) :
    (∀ i e, i + e = d → esp (fugados lam m) (fun j => T (i + j))
      = lam ^ e * (1 - lam) ^ (m + (b * d + i)) * ((i : α) * (bino (m + (b + 1) * d) e : α) + (m : α) * (previo (m - 1 + (b + 1) * d) e : α)))
    ∧ ∀ i, d < i → esp (fugados lam m) (fun j => T (i + j)) = 0 := by
  induction m with
  | zero =>
    constructor
    · intro i e h
      simp only [fugados, esp_pura, Nat.add_zero, Nat.zero_add, Semiring.natCast_zero]
      rw [hT i e h]; grind
    · intro i h; simp only [fugados, esp_pura, Nat.add_zero]; exact hT0 i h
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih
    constructor
    · intro i e h
      rw [fugados_succ]
      have a1 : (fun j => T (i + (1 + j))) = (fun j => T (i + 1 + j)) := by funext j; congr 1; omega
      rw [a1, ih1 i e h]
      have p1 : m + 1 + (b * d + i) = (m + (b * d + i)) + 1 := by omega
      cases e with
      | zero =>
        rw [ih2 (i + 1) (by omega), p1, Semiring.pow_succ, bino_cero, bino_cero]
        simp only [previo, Semiring.natCast_zero, Semiring.pow_zero, Semiring.natCast_one]; grind
      | succ e =>
        rw [ih1 (i + 1) e (by omega), p1]
        have p2 : m + (b * d + (i + 1)) = (m + (b * d + i)) + 1 := by omega
        have p3 : m + 1 + (b + 1) * d = (m + (b + 1) * d) + 1 := by omega
        have p4 : m + 1 - 1 + (b + 1) * d = m + (b + 1) * d := by omega
        rw [p2, p3, p4]
        have q1 : bino (m + (b + 1) * d + 1) (e + 1) = bino (m + (b + 1) * d) e + bino (m + (b + 1) * d) (e + 1) := rfl
        have q2 : ∀ k, previo k (e + 1) = bino k e := fun _ => rfl
        have c1 : ((i + 1 : Nat) : α) = (i : α) + 1 := Semiring.natCast_succ i
        have c2 : ((m + 1 : Nat) : α) = (m : α) + 1 := Semiring.natCast_succ m
        have c3 := Semiring.natCast_add (α := α) (bino (m + (b + 1) * d) e) (bino (m + (b + 1) * d) (e + 1))
        rw [q1, q2, q2, c1, c2, c3, Semiring.pow_succ lam e, Semiring.pow_succ (1 - lam)]
        -- regla de Pascal sobre el término de m, que solo cuenta si m ≥ 1
        have q3 : (m : α) * (bino (m + (b + 1) * d) e : α) = (m : α) * (previo (m - 1 + (b + 1) * d) e : α) + (m : α) * (bino (m - 1 + (b + 1) * d) e : α) := by
          cases m with
          | zero => simp only [Semiring.natCast_zero]; grind
          | succ m =>
            have p5 : m + 1 + (b + 1) * d = (m + 1 - 1 + (b + 1) * d) + 1 := by omega
            rw [p5, bino_pascal, Semiring.natCast_add]; grind
        generalize (1 - lam) ^ (m + (b * d + i)) = y
        generalize lam ^ e = z
        generalize (bino (m + (b + 1) * d) e : α) = B0 at *
        generalize (bino (m + (b + 1) * d) (e + 1) : α) = B1 at *
        generalize (previo (m - 1 + (b + 1) * d) e : α) = P0 at *
        generalize (bino (m - 1 + (b + 1) * d) e : α) = P1 at *
        clear hT hT0 ih1 ih2 a1
        grind
    · intro i h
      rw [fugados_succ, ih2 i h]
      have a1 : (fun j => T (i + (1 + j))) = (fun j => T (i + 1 + j)) := by funext j; congr 1; omega
      rw [a1, ih2 (i + 1) (by omega)]; grind

/-- Ley de la progenie de u saberes: con x = u + d y n > d niveles,
    x·Pr{progenie = x} = u·binom(βx, d)·λ^d·(1 − λ)^((β−1)x+u), con β = b + 1. -/
theorem progenie_ley (lam : α) (b : Nat) : ∀ n d, d + 1 ≤ n → ∀ u,
    ((u + d : Nat) : α) * esp (progenie lam (b + 1) n u) (es (u + d))
      = (u : α) * (bino ((b + 1) * (u + d)) d : α) * lam ^ d * (1 - lam) ^ (b * (u + d) + u) := by
  intro n
  induction n with
  | zero => intro d h; omega
  | succ n ih =>
    intro d hd u
    rw [progenie_succ]
    have e0 : (fun j => esp (progenie lam (b + 1) n j) (fun t => (es (u + d) (u + t) : α))) = (fun j => esp (progenie lam (b + 1) n j) (es d)) := by
      funext j; congr 1; funext t; simp only [es]
      by_cases h : t = d
      · subst h; simp
      · simp [h]
    rw [e0]
    cases d with
    | zero =>
      have e1 : (fun j => esp (progenie lam (b + 1) n j) (es 0)) = (fun j => if j = 0 then (1 : α) else 0) := by
        funext j; by_cases h : j = 0
        · subst h; rw [progenie_cero]; simp [es]
        · rw [progenie_menor lam (b + 1) n j 0 (by omega)]; simp [h]
      rw [e1, fugados_ninguno, bino_cero, Semiring.natCast_one, Semiring.pow_zero]
      have : (b + 1) * u = b * (u + 0) + u := by rw [Nat.add_mul, Nat.one_mul, Nat.add_zero]
      rw [this, Nat.add_zero]; grind
    | succ d =>
      -- T j = (d + 1)·Pr{progenie de j = d + 1}
      let T : Nat → α := fun j => ((d + 1 : Nat) : α) * esp (progenie lam (b + 1) n j) (es (d + 1))
      have hT : ∀ i e, i + e = d + 1 → T i = (i : α) * (bino ((b + 1) * (d + 1)) e : α) * lam ^ e * (1 - lam) ^ (b * (d + 1) + i) := by
        intro i e h
        show ((d + 1 : Nat) : α) * _ = _
        by_cases hi : i = 0
        · subst hi; rw [progenie_cero, Semiring.natCast_zero]
          have : (es (d + 1) 0 : α) = 0 := by simp [es]
          rw [this]; grind
        · have := ih e (by omega) i
          rw [h] at this; exact this
      have hT0 : ∀ i, d + 1 < i → T i = 0 := by
        intro i h; show ((d + 1 : Nat) : α) * _ = 0
        rw [progenie_menor lam (b + 1) n i (d + 1) h]; grind
      have g := (fugados_ley lam b (d + 1) T hT hT0 ((b + 1) * u)).1 0 (d + 1) (by omega)
      simp only [Nat.zero_add, Semiring.natCast_zero] at g
      have e2 : esp (fugados lam ((b + 1) * u)) T = ((d + 1 : Nat) : α) * esp (fugados lam ((b + 1) * u)) (fun j => esp (progenie lam (b + 1) n j) (es (d + 1))) :=
        esp_mul _ _ _
      have e3 : (fun j => T j) = T := rfl
      rw [e3, e2] at g
      generalize esp (fugados lam ((b + 1) * u)) (fun j => esp (progenie lam (b + 1) n j) (es (d + 1))) = Pr at *
      have hdn : ((d + 1 : Nat) : α) ≠ 0 := by
        have := OrderedRing.pos_natCast_of_pos (R := α) (d + 1) (by omega); grind
      have hexp : (b + 1) * u + (b * (d + 1) + 0) = b * (u + (d + 1)) + u := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add b u (d + 1)]; omega
      rw [hexp] at g
      by_cases hu : u = 0
      · subst hu
        simp only [Nat.mul_zero, Semiring.natCast_zero] at g ⊢
        have : Pr = 0 := by grind
        rw [this]; grind
      · -- absorción: (d + 1)·binom(βx, d + 1) = βx·binom(βx − 1, d)
        obtain ⟨M, hM⟩ : ∃ M, (b + 1) * (u + (d + 1)) = M + 1 := ⟨(b + 1) * (u + (d + 1)) - 1, by
          have : 0 < (b + 1) * (u + (d + 1)) := Nat.mul_pos (by omega) (by omega)
          omega⟩
        have hM2 : (b + 1) * u - 1 + (b + 1) * (d + 1) = M := by
          have h1 : (b + 1) * (u + (d + 1)) = (b + 1) * u + (b + 1) * (d + 1) := Nat.mul_add _ _ _
          have h2 : 0 < (b + 1) * u := Nat.mul_pos (by omega) (by omega)
          omega
        have hpre : previo M (d + 1) = bino M d := rfl
        rw [hM2, hpre] at g
        have hab := congrArg (fun t : Nat => (t : α)) (bino_absorbe M d)
        simp only [Semiring.natCast_mul] at hab
        rw [hM]
        have hMx : ((M + 1 : Nat) : α) = ((b + 1 : Nat) : α) * ((u + (d + 1) : Nat) : α) := by rw [← hM, Semiring.natCast_mul]
        rw [hMx] at hab
        have hg2 : (((b + 1) * u : Nat) : α) = ((b + 1 : Nat) : α) * (u : α) := Semiring.natCast_mul _ _
        rw [hg2] at g
        generalize ((u + (d + 1) : Nat) : α) = x at *
        generalize ((d + 1 : Nat) : α) = q at *
        generalize ((b + 1 : Nat) : α) = βa at *
        generalize (bino (M + 1) (d + 1) : α) = B1 at *
        generalize (bino M d : α) = B0 at *
        generalize lam ^ (d + 1) = z at *
        generalize (1 - lam) ^ (b * (u + (d + 1)) + u) = y at *
        generalize (u : α) = ua at *
        have h1 : q * (x * Pr) = q * (ua * B1 * z * y) := by
          have l1 : q * (x * Pr) = x * (q * Pr) := by grind
          have l2 : q * (ua * B1 * z * y) = ua * z * y * (q * B1) := by grind
          rw [l1, l2, g, hab]; grind
        have h2 : q * (x * Pr - ua * B1 * z * y) = 0 := by grind
        have h3 : x * Pr - ua * B1 * z * y = 0 := by
          have : q⁻¹ * (q * (x * Pr - ua * B1 * z * y)) = x * Pr - ua * B1 * z * y := by grind
          rw [h2] at this; grind
        grind

/-- Teorema 2, punto 5. Ley del cierre, con β = b + 1 insumos: para todo n ≥ x,
    Pr{C(n) = x} = (1/x)·binom(βx, x − 1)·λ^(x−1)·(1 − λ)^((β−1)·x + 1). -/
theorem teorema2_ley (lam : α) (b x n : Nat) (hx : 1 ≤ x) (hn : x ≤ n) :
    esp (cierre lam (b + 1) n) (es x) = 1 / (x : α) * (bino ((b + 1) * x) (x - 1) : α) * lam ^ (x - 1) * (1 - lam) ^ (b * x + 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, x = 1 + d := ⟨x - 1, by omega⟩
  have h := progenie_ley lam b n d (by omega) 1
  rw [← cierre_progenie] at h
  have hne : ((1 + d : Nat) : α) ≠ 0 := by have := OrderedRing.pos_natCast_of_pos (R := α) (1 + d) hx; grind
  have e : 1 + d - 1 = d := by omega
  rw [e]; rw [Semiring.natCast_one] at h
  generalize ((1 + d : Nat) : α) = q at *
  generalize esp (cierre lam (b + 1) n) (es (1 + d)) = Pr at *
  generalize (bino ((b + 1) * (1 + d)) d : α) = B at *
  generalize lam ^ d = z at *
  generalize (1 - lam) ^ (b * (1 + d) + 1) = y at *
  grind

/-- La misma ley para lo que exigen u interfaces: Pr{S = x} = (u/x)·binom(βx, x − u)·λ^(x−u)·(1 − λ)^((β−1)·x + u). -/
theorem teorema2_ley_interfaces (lam : α) (b u x n : Nat) (hx : 1 ≤ x) (hu : u ≤ x) (hn : x - u + 1 ≤ n) :
    esp (copias u (cierre lam (b + 1) n)) (es x) = (u : α) / (x : α) * (bino ((b + 1) * x) (x - u) : α) * lam ^ (x - u) * (1 - lam) ^ (b * x + u) := by
  obtain ⟨d, rfl⟩ : ∃ d, x = u + d := ⟨x - u, by omega⟩
  have e : u + d - u = d := by omega
  have h := progenie_ley lam b n d (by omega) u
  rw [← interfaces_progenie] at h
  have hne : ((u + d : Nat) : α) ≠ 0 := by have := OrderedRing.pos_natCast_of_pos (R := α) (u + d) hx; grind
  rw [e]
  generalize ((u + d : Nat) : α) = q at *
  generalize esp (copias u (cierre lam (b + 1) n)) (es (u + d)) = Pr at *
  generalize (bino ((b + 1) * (u + d)) d : α) = B at *
  generalize lam ^ d = z at *
  generalize (1 - lam) ^ (b * (u + d) + u) = y at *
  generalize (u : α) = ua at *
  grind
end
end Ignorancia

/-
  Teorema 2 bis (capacidad con consulta).
  Vale para cualquier distribución del número de saberes exigidos, finita o infinita, con media finita.
-/

namespace Ignorancia
section
variable {α : Type} [Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [OrderedRing α]

/-- Lo único que se usa de una media: que es lineal, monótona y vale 1 en la constante 1.
    Lo cumplen las sumas ponderadas finitas y las series de probabilidades. -/
structure Esperanza (α : Type) [Field α] [LE α] [LT α] (W : Type) where
  integrable : (W → α) → Prop
  E : (W → α) → α
  const_int : ∀ c, integrable (fun _ => c)
  const_E : ∀ c, E (fun _ => c) = c
  add_int : ∀ {f g}, integrable f → integrable g → integrable (fun ω => f ω + g ω)
  add_E : ∀ {f g}, integrable f → integrable g → E (fun ω => f ω + g ω) = E f + E g
  mul_int : ∀ {f} (c : α), integrable f → integrable (fun ω => c * f ω)
  mul_E : ∀ {f} (c : α), integrable f → E (fun ω => c * f ω) = c * E f
  dom : ∀ {f g}, integrable g → (∀ ω, 0 ≤ f ω) → (∀ ω, f ω ≤ g ω) → integrable f
  mono : ∀ {f g}, integrable f → integrable g → (∀ ω, f ω ≤ g ω) → E f ≤ E g

/-- Parte positiva: el exceso sobre la reserva. -/
noncomputable def pp (x : α) : α := by classical exact if 0 ≤ x then x else 0

theorem pp_nonneg (x : α) : 0 ≤ pp x := by unfold pp; grind
theorem pp_le {x y : α} (h : x ≤ y) (hy : 0 ≤ y) : pp x ≤ y := by unfold pp; grind

theorem punto_mayor (s : α) {y z : α} (h : y ≤ z) [Decidable (y < s)] :
    pp (s - y) ≤ pp (s - z) + (z - y) * (if y < s then 1 else 0) := by
  by_cases h1 : y < s
  · rw [if_pos h1]; unfold pp; grind
  · rw [if_neg h1]; unfold pp; grind

theorem punto_markov {s t : α} (hs : 0 ≤ s) [Decidable (t < s)] :
    t * (if t < s then 1 else 0) ≤ s := by
  by_cases h1 : t < s
  · rw [if_pos h1]; grind
  · rw [if_neg h1]; grind

theorem punto_tramo (s y : α) [Decidable (y < s)] :
    (if y < s then s else 0) = pp (s - y) + y * (if y < s then 1 else 0) := by
  by_cases h1 : y < s
  · rw [if_pos h1, if_pos h1]; unfold pp; grind
  · rw [if_neg h1, if_neg h1]; unfold pp; grind

theorem punto_scarf (s y w : α) (hw : 0 < w) :
    pp (s - y) ≤ ((1 / w) / 4) * (s * s) + (((1 - y * (1 / w)) / 2) * s + ((y * y * (1 / w) + w) / 4 - y / 2)) := by
  have hne : w ≠ 0 := by grind
  have hinv : 0 ≤ 1 / w := by have := Field.IsOrdered.inv_pos_iff.mpr hw; grind
  have h1 : 0 ≤ (s - y - w) ^ 2 * (1 / w) := OrderedRing.mul_nonneg OrderedRing.sq_nonneg hinv
  have h2 : 0 ≤ (s - y + w) ^ 2 * (1 / w) := OrderedRing.mul_nonneg OrderedRing.sq_nonneg hinv
  have e1 : (s - y - w) ^ 2 * (1 / w) = (s - y) * (s - y) * (1 / w) - 2 * (s - y) + w := by grind
  have e2 : (s - y + w) ^ 2 * (1 / w) = (s - y) * (s - y) * (1 / w) + 2 * (s - y) + w := by grind
  have e3 : ((1 / w) / 4) * (s * s) + (((1 - y * (1 / w)) / 2) * s + ((y * y * (1 / w) + w) / 4 - y / 2))
      = ((s - y) * (s - y) * (1 / w) + w) / 4 + (s - y) / 2 := by grind
  rw [e3]; rw [e1] at h1; rw [e2] at h2
  unfold pp; split <;> grind

/-- Un conjunto no vacío de naturales tiene mínimo. -/
theorem minimo {P : Nat → Prop} (h : ∃ n, P n) : ∃ n, P n ∧ ∀ m, m < n → ¬ P m := by
  classical
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hm : ∃ m, m < n ∧ P m
    · obtain ⟨m, hlt, hPm⟩ := hm; exact ih m hlt hPm
    · exact ⟨n, hn, fun m hlt hPm => hm ⟨m, hlt, hPm⟩⟩

variable {W : Type} (𝔼 : Esperanza α W) (S : W → Nat)

/-- Media de S, el número de saberes que exigen las interfaces de una persona. -/
def media : α := 𝔼.E (fun ω => (S ω : α))
/-- Pr{S > y}: probabilidad de que la reserva y se desborde. -/
noncomputable def desborda (y : α) : α := by classical exact 𝔼.E (fun ω => if y < (S ω : α) then 1 else 0)
/-- E[(S − y)⁺]: exceso medio sobre la reserva. -/
noncomputable def exceso (y : α) : α := 𝔼.E (fun ω => pp ((S ω : α) - y))
/-- Coste, en usos, de reservar y y consultar el resto a un experto que cuesta Ω veces más. -/
noncomputable def coste (Ω y : α) : α := y + Ω * exceso 𝔼 S y

variable {𝔼 S}

theorem S_nonneg (ω : W) : (0 : α) ≤ (S ω : α) := OrderedRing.natCast_nonneg

theorem exceso_int (hS : 𝔼.integrable (fun ω => (S ω : α))) {y : α} (hy : 0 ≤ y) :
    𝔼.integrable (fun ω => pp ((S ω : α) - y)) :=
  𝔼.dom hS (fun _ => pp_nonneg _) (fun ω => pp_le (by grind) (S_nonneg ω))

theorem ind_int (A : W → Prop) [DecidablePred A] : 𝔼.integrable (fun ω => if A ω then (1 : α) else 0) :=
  𝔼.dom (𝔼.const_int 1) (fun ω => by grind) (fun ω => by grind)

/-- Con reserva cero, el coste es Ω veces la media. -/
theorem coste_cero (Ω : α) : coste 𝔼 S Ω 0 = Ω * media 𝔼 S := by
  have : (fun ω => pp ((S ω : α) - 0)) = (fun ω => (S ω : α)) := by
    funext ω; have := S_nonneg (α := α) (S := S) ω; unfold pp; grind
  unfold coste exceso media; rw [this]; grind

/-- Ninguna reserva cuesta menos que la media. -/
theorem media_le_coste (hS : 𝔼.integrable (fun ω => (S ω : α))) {Ω y : α} (hΩ : 1 ≤ Ω) (hy : 0 ≤ y) :
    media 𝔼 S ≤ coste 𝔼 S Ω y := by
  have hi := exceso_int (𝔼 := 𝔼) hS hy
  have h : media 𝔼 S ≤ 𝔼.E (fun ω => y + pp ((S ω : α) - y)) := by
    apply 𝔼.mono hS (𝔼.add_int (𝔼.const_int y) hi)
    intro ω; unfold pp; grind
  rw [𝔼.add_E (𝔼.const_int y) hi, 𝔼.const_E] at h
  have he : 0 ≤ exceso 𝔼 S y := by
    have := 𝔼.mono (𝔼.const_int 0) hi (fun ω => pp_nonneg _)
    rw [𝔼.const_E] at this; exact this
  have := OrderedRing.mul_le_mul_of_nonneg_right hΩ he
  unfold coste; unfold exceso at *; grind

/-- Reservas mayores que y: el coste no baja si Pr{S > y} ≤ 1/Ω. -/
theorem coste_mayor (hS : 𝔼.integrable (fun ω => (S ω : α))) {Ω y z : α} (hΩ : 0 < Ω) (hy : 0 ≤ y) (hz : y ≤ z)
    (hq : desborda 𝔼 S y ≤ 1 / Ω) : coste 𝔼 S Ω y ≤ coste 𝔼 S Ω z := by
  classical
  have hzn : 0 ≤ z := by grind
  have i1 := exceso_int (𝔼 := 𝔼) hS hzn
  have i2 : 𝔼.integrable (fun ω => if y < (S ω : α) then (1 : α) else 0) := ind_int _
  have h : exceso 𝔼 S y ≤ 𝔼.E (fun ω => pp ((S ω : α) - z) + (z - y) * (if y < (S ω : α) then 1 else 0)) := by
    exact 𝔼.mono (exceso_int hS hy) (𝔼.add_int i1 (𝔼.mul_int _ i2)) (fun ω => punto_mayor _ hz)
  rw [𝔼.add_E i1 (𝔼.mul_int _ i2), 𝔼.mul_E _ i2] at h
  have hd : 𝔼.E (fun ω => if y < (S ω : α) then (1 : α) else 0) = desborda 𝔼 S y := by unfold desborda; congr
  rw [hd] at h
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hq (show 0 ≤ z - y by grind)
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left h (show 0 ≤ Ω by grind)
  have h3 := OrderedRing.mul_le_mul_of_nonneg_left h1 (show 0 ≤ Ω by grind)
  have hne : Ω ≠ 0 := by grind
  unfold coste
  have : Ω * ((z - y) * (1 / Ω)) = z - y := by grind
  have e : 𝔼.E (fun ω => pp ((S ω : α) - z)) = exceso 𝔼 S z := rfl
  rw [e] at h2; grind

/-- Reservas menores que y: cuestan estrictamente más si Pr{S ≥ y} > 1/Ω. -/
theorem coste_menor (hS : 𝔼.integrable (fun ω => (S ω : α))) {Ω z : α} {y : Nat} (hΩ : 0 < Ω) (hz : 0 ≤ z) (hzy : z < (y : α))
    [DecidablePred fun ω => y ≤ S ω]
    (hq : 1 / Ω < 𝔼.E (fun ω => if y ≤ S ω then 1 else 0)) : coste 𝔼 S Ω (y : α) < coste 𝔼 S Ω z := by
  have hyn : 0 ≤ (y : α) := OrderedRing.natCast_nonneg
  have i1 := exceso_int (𝔼 := 𝔼) hS hyn
  have i2 : 𝔼.integrable (fun ω => if y ≤ S ω then (1 : α) else 0) := ind_int _
  have h : 𝔼.E (fun ω => pp ((S ω : α) - y) + ((y : α) - z) * (if y ≤ S ω then 1 else 0)) ≤ exceso 𝔼 S z := by
    apply 𝔼.mono (𝔼.add_int i1 (𝔼.mul_int _ i2)) (exceso_int hS hz)
    intro ω
    have hc : y ≤ S ω → (y : α) ≤ (S ω : α) := OrderedRing.natCast_le_natCast_of_le _ _
    have hc' : ¬ y ≤ S ω → (S ω : α) < (y : α) := fun h => OrderedRing.natCast_lt_natCast_of_lt _ _ (by omega)
    unfold pp
    by_cases hs : y ≤ S ω
    · have := hc hs; simp only [hs, if_true]; grind
    · have := hc' hs; simp only [hs, if_false]; grind
  rw [𝔼.add_E i1 (𝔼.mul_int _ i2), 𝔼.mul_E _ i2] at h
  have hne : Ω ≠ 0 := by grind
  have h1 : ((y : α) - z) * (1 / Ω) < ((y : α) - z) * 𝔼.E (fun ω => if y ≤ S ω then 1 else 0) :=
    (Field.IsOrdered.mul_lt_mul_iff_of_pos_left (show 0 < (y : α) - z by grind)).mpr hq
  have h2 := (Field.IsOrdered.mul_lt_mul_iff_of_pos_left hΩ).mpr h1
  have h3 := OrderedRing.mul_le_mul_of_nonneg_left h (show 0 ≤ Ω by grind)
  have e1 : Ω * (((y : α) - z) * (1 / Ω)) = (y : α) - z := by grind
  have e : 𝔼.E (fun ω => pp ((S ω : α) - (y : α))) = exceso 𝔼 S (y : α) := rfl
  rw [e] at h3
  unfold coste; grind

/-- Teorema 2 bis, punto 1 (reserva óptima). Hay una reserva entera y que minimiza el coste total; se desborda con
    probabilidad 1/Ω como máximo, y cualquier reserva menor se desborda con probabilidad mayor que 1/Ω y cuesta más.
    `hArq` es la propiedad arquimediana, que los números reales cumplen. -/
theorem teorema2bis_reserva (hS : 𝔼.integrable (fun ω => (S ω : α))) {Ω : α} (hΩ : 1 ≤ Ω)
    (hArq : ∃ n : Nat, Ω * media 𝔼 S ≤ (n : α)) :
    ∃ y : Nat, desborda 𝔼 S (y : α) ≤ 1 / Ω
      ∧ (∀ z : α, 0 ≤ z → z < (y : α) → 1 / Ω < desborda 𝔼 S z)
      ∧ (∀ z : α, 0 ≤ z → coste 𝔼 S Ω (y : α) ≤ coste 𝔼 S Ω z)
      ∧ (∀ z : α, 0 ≤ z → z < (y : α) → coste 𝔼 S Ω (y : α) < coste 𝔼 S Ω z) := by
  classical
  have hΩ0 : 0 < Ω := by grind
  have hne : Ω ≠ 0 := by grind
  -- existe alguna reserva con riesgo ≤ 1/Ω (desigualdad de Markov)
  have hex : ∃ n : Nat, desborda 𝔼 S (n : α) ≤ 1 / Ω := by
    obtain ⟨n, hn⟩ := hArq
    refine ⟨n + 1, ?_⟩
    have hn1 : (0 : α) < ((n + 1 : Nat) : α) := OrderedRing.pos_natCast_of_pos _ (by omega)
    have hn2 : (n : α) ≤ ((n + 1 : Nat) : α) := OrderedRing.natCast_le_natCast_of_le _ _ (by omega)
    have i2 : 𝔼.integrable (fun ω => if ((n + 1 : Nat) : α) < (S ω : α) then (1 : α) else 0) := ind_int _
    have hm : 𝔼.E (fun ω => ((n + 1 : Nat) : α) * (if ((n + 1 : Nat) : α) < (S ω : α) then 1 else 0)) ≤ media 𝔼 S := by
      exact 𝔼.mono (𝔼.mul_int _ i2) hS (fun ω => punto_markov (S_nonneg ω))
    rw [𝔼.mul_E _ i2] at hm
    have hd : 𝔼.E (fun ω => if ((n + 1 : Nat) : α) < (S ω : α) then (1 : α) else 0) = desborda 𝔼 S ((n + 1 : Nat) : α) := by
      unfold desborda; congr
    rw [hd] at hm
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left hm (show 0 ≤ Ω by grind)
    have h2 : (desborda 𝔼 S ((n + 1 : Nat) : α) * Ω) * ((n + 1 : Nat) : α) ≤ 1 * ((n + 1 : Nat) : α) := by grind
    have h3 := (Field.IsOrdered.mul_le_mul_iff_of_pos_right hn1).mp h2
    exact le_div_de hΩ0 h3
  obtain ⟨y, hy, hmin⟩ := minimo hex
  have hyn : 0 ≤ (y : α) := OrderedRing.natCast_nonneg
  -- por ser y la primera, Pr{S ≥ y} > 1/Ω si y > 0
  have hge : 0 < y → 1 / Ω < 𝔼.E (fun ω => if y ≤ S ω then (1 : α) else 0) := by
    intro hpos
    have h := hmin (y - 1) (by omega)
    have e : desborda 𝔼 S ((y - 1 : Nat) : α) = 𝔼.E (fun ω => if y ≤ S ω then (1 : α) else 0) := by
      unfold desborda; congr; funext ω
      by_cases hs : y ≤ S ω
      · have : ((y - 1 : Nat) : α) < (S ω : α) := OrderedRing.natCast_lt_natCast_of_lt _ _ (by omega)
        simp [hs, this]
      · have : (S ω : α) ≤ ((y - 1 : Nat) : α) := OrderedRing.natCast_le_natCast_of_le _ _ (by omega)
        have h' : ¬ ((y - 1 : Nat) : α) < (S ω : α) := by grind
        simp [hs, h']
    rw [e] at h; grind
  have hposde : ∀ z : α, 0 ≤ z → z < (y : α) → 0 < y := by
    intro z hz hzy
    cases y with
    | zero => rw [Semiring.natCast_zero] at hzy; grind
    | succ n => omega
  have hmenor : ∀ z : α, 0 ≤ z → z < (y : α) → coste 𝔼 S Ω (y : α) < coste 𝔼 S Ω z :=
    fun z hz hzy => coste_menor hS hΩ0 hz hzy (hge (hposde z hz hzy))
  refine ⟨y, hy, ?_, ?_, hmenor⟩
  · intro z hz hzy
    have h := hge (hposde z hz hzy)
    have hm : 𝔼.E (fun ω => if y ≤ S ω then (1 : α) else 0) ≤ desborda 𝔼 S z := by
      unfold desborda
      apply 𝔼.mono (ind_int _) (ind_int _)
      intro ω
      by_cases hs : y ≤ S ω
      · have h1 : (y : α) ≤ (S ω : α) := OrderedRing.natCast_le_natCast_of_le _ _ hs
        have h2 : z < (S ω : α) := by grind
        simp only [hs, h2, if_true]; grind
      · simp only [hs, if_false]; grind
    grind
  · intro z hz
    by_cases hzy : z < (y : α)
    · have := hmenor z hz hzy; grind
    · exact coste_mayor hS hΩ0 hyn (by grind) hy

/-- El coste mínimo es Ω·(E[S; S > y] + y·(1/Ω − Pr{S > y})): la media de S en la fracción 1/Ω de los casos
    más exigentes (completada, si hace falta, con casos de valor y). -/
theorem teorema2bis_media_de_los_peores (hS : 𝔼.integrable (fun ω => (S ω : α))) {Ω y : α} (hΩ : 1 ≤ Ω) (hy : 0 ≤ y)
    [DecidablePred fun ω => y < (S ω : α)] :
    coste 𝔼 S Ω y = Ω * (𝔼.E (fun ω => if y < (S ω : α) then (S ω : α) else 0) + y * (1 / Ω - desborda 𝔼 S y)) := by
  have i2 : 𝔼.integrable (fun ω => if y < (S ω : α) then (1 : α) else 0) := ind_int _
  have i1 := exceso_int (𝔼 := 𝔼) hS hy
  have e : (fun ω => if y < (S ω : α) then (S ω : α) else 0)
      = (fun ω => pp ((S ω : α) - y) + y * (if y < (S ω : α) then 1 else 0)) := by
    funext ω; exact punto_tramo _ _
  rw [e, 𝔼.add_E i1 (𝔼.mul_int _ i2), 𝔼.mul_E _ i2]
  have hd : 𝔼.E (fun ω => if y < (S ω : α) then (1 : α) else 0) = desborda 𝔼 S y := by
    unfold desborda; congr 1; funext ω; by_cases h : y < (S ω : α) <;> simp [h]
  have he : 𝔼.E (fun ω => pp ((S ω : α) - y)) = exceso 𝔼 S y := rfl
  rw [hd, he]
  have hne : Ω ≠ 0 := by grind
  unfold coste; grind

/-- Cota del exceso medio con la media m y la varianza v (Scarf). -/
theorem exceso_le (hS : 𝔼.integrable (fun ω => (S ω : α))) (hS2 : 𝔼.integrable (fun ω => (S ω : α) * (S ω : α)))
    {v y w : α} (hv : 𝔼.E (fun ω => (S ω : α) * (S ω : α)) = v + media 𝔼 S * media 𝔼 S) (hy : 0 ≤ y) (hw : 0 < w) :
    exceso 𝔼 S y ≤ (((v + (media 𝔼 S - y) * (media 𝔼 S - y)) / w + w) / 2 + (media 𝔼 S - y)) / 2 := by
  have hne : w ≠ 0 := by grind
  have hinv : 0 < 1 / w := by
    have := Field.IsOrdered.inv_pos_iff.mpr hw; grind
  -- cota punto a punto por un polinomio en S
  let a : α := (1 / w) / 4
  let b : α := (1 - y * (1 / w)) / 2
  let c : α := (y * y * (1 / w) + w) / 4 - y / 2
  have hp : ∀ ω, pp ((S ω : α) - y) ≤ a * ((S ω : α) * (S ω : α)) + (b * (S ω : α) + c) :=
    fun ω => punto_scarf _ _ _ hw
  have i3 := 𝔼.add_int (𝔼.mul_int b hS) (𝔼.const_int c)
  have h := 𝔼.mono (exceso_int hS hy) (𝔼.add_int (𝔼.mul_int a hS2) i3) hp
  rw [𝔼.add_E (𝔼.mul_int a hS2) i3, 𝔼.add_E (𝔼.mul_int b hS) (𝔼.const_int c), 𝔼.mul_E _ hS2, 𝔼.mul_E _ hS, 𝔼.const_E, hv] at h
  have hm : 𝔼.E (fun ω => (S ω : α)) = media 𝔼 S := rfl
  rw [hm] at h
  unfold exceso; grind

/-- Teorema 2 bis, segunda cota superior: alguna reserva cuesta como máximo m + √((Ω − 1)·v).
    Las raíces se dan por sus cuadrados: σ² = v y q² = Ω − 1. -/
theorem teorema2bis_scarf (hS : 𝔼.integrable (fun ω => (S ω : α))) (hS2 : 𝔼.integrable (fun ω => (S ω : α) * (S ω : α)))
    {Ω σ q : α} (hΩ : 1 ≤ Ω) (hσ : 0 ≤ σ) (hq : 0 ≤ q) (hq2 : q * q = Ω - 1)
    (hv : 𝔼.E (fun ω => (S ω : α) * (S ω : α)) = σ * σ + media 𝔼 S * media 𝔼 S) :
    ∃ y : α, 0 ≤ y ∧ coste 𝔼 S Ω y ≤ media 𝔼 S + q * σ := by
  have hm0 : 0 ≤ media 𝔼 S := by
    have := 𝔼.mono (𝔼.const_int 0) hS (fun ω => S_nonneg ω); rw [𝔼.const_E] at this; exact this
  by_cases hq0 : q = 0
  · refine ⟨0, by grind, ?_⟩
    have : Ω = 1 := by grind
    rw [coste_cero, this, hq0]; grind
  by_cases hσ0 : σ = 0
  · refine ⟨media 𝔼 S, hm0, ?_⟩
    have hx : exceso 𝔼 S (media 𝔼 S) ≤ 0 := by
      by_cases hpos : 0 < exceso 𝔼 S (media 𝔼 S)
      · have h := exceso_le hS hS2 hv hm0 hpos
        rw [hσ0] at h
        have hne : exceso 𝔼 S (media 𝔼 S) ≠ 0 := by grind
        grind
      · grind
    have := OrderedRing.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ Ω by grind) hx
    unfold coste; rw [hσ0]; grind
  have hqp : 0 < q := by grind
  have hσp : 0 < σ := by grind
  have hinv : 0 < 1 / q := by have := Field.IsOrdered.inv_pos_iff.mpr hqp; grind
  have hr : 0 < σ * (1 / q) := OrderedRing.mul_pos hσp hinv
  by_cases hy : 0 ≤ media 𝔼 S + σ * (1 / q) * (Ω - 2) / 2
  · refine ⟨media 𝔼 S + σ * (1 / q) * (Ω - 2) / 2, hy, ?_⟩
    have hw : 0 < σ * (1 / q) * Ω / 2 := by
      have := OrderedRing.mul_pos hr (show 0 < Ω by grind); grind
    have h := exceso_le hS hS2 hv hy hw
    have hΩn : Ω ≠ 0 := by grind
    have hσn : σ ≠ 0 := hσ0
    have e : ((σ * σ + (media 𝔼 S - (media 𝔼 S + σ * (1 / q) * (Ω - 2) / 2)) * (media 𝔼 S - (media 𝔼 S + σ * (1 / q) * (Ω - 2) / 2))) / (σ * (1 / q) * Ω / 2)
        + σ * (1 / q) * Ω / 2) / 2 + (media 𝔼 S - (media 𝔼 S + σ * (1 / q) * (Ω - 2) / 2)) = σ * (1 / q) := by
      have hk : σ * σ + (media 𝔼 S - (media 𝔼 S + σ * (1 / q) * (Ω - 2) / 2)) * (media 𝔼 S - (media 𝔼 S + σ * (1 / q) * (Ω - 2) / 2))
          = (σ * (1 / q) * Ω / 2) * (σ * (1 / q) * Ω / 2) := by grind
      rw [hk]
      have hwn : σ * (1 / q) * Ω / 2 ≠ 0 := by grind
      have : (σ * (1 / q) * Ω / 2) * (σ * (1 / q) * Ω / 2) / (σ * (1 / q) * Ω / 2) = σ * (1 / q) * Ω / 2 := by
        generalize σ * (1 / q) * Ω / 2 = t at hwn ⊢; grind
      rw [this]; grind
    rw [e] at h
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left h (show 0 ≤ Ω by grind)
    unfold coste
    have fin : σ * (1 / q) * (Ω - 2) / 2 + Ω * (σ * (1 / q) / 2) = q * σ := by
      have : Ω = q * q + 1 := by grind
      rw [this]; grind
    grind
  · refine ⟨0, by grind, ?_⟩
    rw [coste_cero]
    have h1 : media 𝔼 S < σ * (1 / q) * (2 - Ω) / 2 := by grind
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left (show media 𝔼 S ≤ σ * (1 / q) * (2 - Ω) / 2 by grind) (show 0 ≤ Ω - 1 by grind)
    have h3 : (Ω - 1) * (σ * (1 / q) * (2 - Ω) / 2) = q * σ * (2 - Ω) / 2 := by rw [← hq2]; grind
    rw [h3] at h2
    have h4 : 0 ≤ q * σ * Ω := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hq hσ) (by grind)
    grind

/-- `EsPi Ω P`: P es Π(u), el menor coste posible. -/
def EsPi (𝔼 : Esperanza α W) (S : W → Nat) (Ω P : α) : Prop :=
  (∃ y : α, 0 ≤ y ∧ coste 𝔼 S Ω y = P) ∧ ∀ z : α, 0 ≤ z → P ≤ coste 𝔼 S Ω z

/-- Π(u) existe. -/
theorem pi_existe (hS : 𝔼.integrable (fun ω => (S ω : α))) {Ω : α} (hΩ : 1 ≤ Ω)
    (hArq : ∃ n : Nat, Ω * media 𝔼 S ≤ (n : α)) : ∃ P, EsPi 𝔼 S Ω P := by
  obtain ⟨y, _, _, h, _⟩ := teorema2bis_reserva hS hΩ hArq
  exact ⟨_, ⟨(y : α), OrderedRing.natCast_nonneg, rfl⟩, h⟩

/-- Teorema 2 bis, punto 2: m ≤ Π ≤ Ω·m y Π ≤ m + √((Ω − 1)·v). -/
theorem teorema2bis_cotas (hS : 𝔼.integrable (fun ω => (S ω : α))) {Ω P : α} (hΩ : 1 ≤ Ω) (hP : EsPi 𝔼 S Ω P) :
    media 𝔼 S ≤ P ∧ P ≤ Ω * media 𝔼 S
    ∧ (∀ σ q : α, 0 ≤ σ → 0 ≤ q → q * q = Ω - 1 → 𝔼.integrable (fun ω => (S ω : α) * (S ω : α)) →
        𝔼.E (fun ω => (S ω : α) * (S ω : α)) = σ * σ + media 𝔼 S * media 𝔼 S → P ≤ media 𝔼 S + q * σ) := by
  obtain ⟨⟨y, hy, e⟩, h⟩ := hP
  refine ⟨?_, ?_, ?_⟩
  · rw [← e]; exact media_le_coste hS hΩ hy
  · have := h 0 (by grind); rw [coste_cero] at this; exact this
  · intro σ q hσ hq hq2 hS2 hv
    obtain ⟨z, hz, hc⟩ := teorema2bis_scarf hS hS2 hΩ hσ hq hq2 hv
    have := h z hz; grind

/-- Con Ω = 1, Π es la media: se recupera el teorema 1. -/
theorem teorema2bis_uno (hS : 𝔼.integrable (fun ω => (S ω : α))) {P : α} (hP : EsPi 𝔼 S 1 P) : P = media 𝔼 S := by
  have h := teorema2bis_cotas hS (show (1 : α) ≤ 1 by grind) hP
  grind

/-- Π crece con el coste relativo del experto. -/
theorem pi_crece_con_Ω (hS : 𝔼.integrable (fun ω => (S ω : α))) {Ω Ω' P P' : α} (hle : Ω ≤ Ω')
    (hP : EsPi 𝔼 S Ω P) (hP' : EsPi 𝔼 S Ω' P') : P ≤ P' := by
  obtain ⟨⟨y, hy, e⟩, _⟩ := hP'
  have h := hP.2 y hy
  have hx : 0 ≤ exceso 𝔼 S y := by
    have := 𝔼.mono (𝔼.const_int 0) (exceso_int hS hy) (fun ω => pp_nonneg _)
    rw [𝔼.const_E] at this; exact this
  have := OrderedRing.mul_le_mul_of_nonneg_right hle hx
  rw [← e]; unfold coste at *; grind

/-- Π crece con la fuga: si en cada caso se exigen al menos tantos saberes, el coste no baja. -/
theorem pi_crece_con_fuga {S' : W → Nat} (hS : 𝔼.integrable (fun ω => (S ω : α))) (hS' : 𝔼.integrable (fun ω => (S' ω : α)))
    (hle : ∀ ω, S ω ≤ S' ω) {Ω P P' : α} (hΩ : 1 ≤ Ω) (hP : EsPi 𝔼 S Ω P) (hP' : EsPi 𝔼 S' Ω P') : P ≤ P' := by
  obtain ⟨⟨y, hy, e⟩, _⟩ := hP'
  have h := hP.2 y hy
  have hx : exceso 𝔼 S y ≤ exceso 𝔼 S' y := by
    apply 𝔼.mono (exceso_int hS hy) (exceso_int hS' hy)
    intro ω
    have : (S ω : α) ≤ (S' ω : α) := OrderedRing.natCast_le_natCast_of_le _ _ (hle ω)
    unfold pp; grind
  have := OrderedRing.mul_le_mul_of_nonneg_left hx (show 0 ≤ Ω by grind)
  rw [← e]; unfold coste at *; grind

/-- Teorema 2 bis, punto 3: la capacidad K*(Ω) = (N/ρ)·(k − i·Π) no crece con Ω y, con Ω = 1, es la del teorema 1. -/
theorem teorema2bis_capacidad (hS : 𝔼.integrable (fun ω => (S ω : α))) {N ρ k i Ω Ω' P P' : α} (hN : 0 ≤ N) (hρ : 0 < ρ) (hi : 0 ≤ i)
    (hle : Ω ≤ Ω') (hP : EsPi 𝔼 S Ω P) (hP' : EsPi 𝔼 S Ω' P') :
    N / ρ * (k - i * P') ≤ N / ρ * (k - i * P)
    ∧ (Ω = 1 → N / ρ * (k - i * P) = N / ρ * (k - i * media 𝔼 S)) := by
  constructor
  · have h := pi_crece_con_Ω hS hle hP hP'
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left h hi
    have hinv := Field.IsOrdered.inv_pos_iff.mpr hρ
    have h2 : 0 ≤ N / ρ := by
      have := OrderedRing.mul_nonneg hN (show 0 ≤ ρ⁻¹ by grind); grind
    exact OrderedRing.mul_le_mul_of_nonneg_left (by grind) h2
  · intro h; subst h; rw [teorema2bis_uno hS hP]

/-- Un seguro, no una defensa frente al fallo general (1): la carga media total es la suma de las medias,
    sean o no independientes los fallos de unas personas y de otras. -/
theorem carga_media_total {Per : Type} (l : List Per) (T : Per → W → Nat)
    (hT : ∀ p ∈ l, 𝔼.integrable (fun ω => (T p ω : α))) {y : α} (hy : 0 ≤ y) :
    𝔼.integrable (fun ω => suma l (fun p => pp ((T p ω : α) - y)))
    ∧ 𝔼.E (fun ω => suma l (fun p => pp ((T p ω : α) - y))) = suma l (fun p => exceso 𝔼 (T p) y) := by
  induction l with
  | nil => simp only [suma_nil]; exact ⟨𝔼.const_int 0, 𝔼.const_E 0⟩
  | cons p l ih =>
    have h1 := exceso_int (𝔼 := 𝔼) (hT p (by simp)) hy
    have h2 := ih (fun q hq => hT q (by simp [hq]))
    simp only [suma_cons]
    refine ⟨𝔼.add_int h1 h2.1, ?_⟩
    rw [𝔼.add_E h1 h2.1, h2.2]; rfl

/-- Un seguro, no una defensa frente al fallo general (2): si el fallo es común a todos, la carga por persona,
    dado que llega, es de media al menos Ω veces la carga media presupuestada. -/
theorem carga_si_falla_todo (hS : 𝔼.integrable (fun ω => (S ω : α))) {Ω y : α} (hΩ : 1 ≤ Ω) (hy : 0 ≤ y)
    (hq : desborda 𝔼 S y ≤ 1 / Ω) (hpos : 0 < desborda 𝔼 S y) :
    Ω * (Ω * exceso 𝔼 S y) ≤ (Ω * exceso 𝔼 S y) / desborda 𝔼 S y := by
  apply le_div_de hpos
  have hx : 0 ≤ exceso 𝔼 S y := by
    have := 𝔼.mono (𝔼.const_int 0) (exceso_int hS hy) (fun ω => pp_nonneg _)
    rw [𝔼.const_E] at this; exact this
  have hne : Ω ≠ 0 := by grind
  have h1 : Ω * desborda 𝔼 S y ≤ 1 := by
    have := OrderedRing.mul_le_mul_of_nonneg_left hq (show 0 ≤ Ω by grind); grind
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left h1 (OrderedRing.mul_nonneg (show 0 ≤ Ω by grind) hx)
  grind
/-- Teorema 2, punto 7 (margen): si el presupuesto cubre la media más z desviaciones típicas, con z² = (1 − ε)/ε,
    la probabilidad de desbordarlo no supera ε (desigualdad de Cantelli). -/
theorem teorema2_margen (hS : 𝔼.integrable (fun ω => (S ω : α))) (hS2 : 𝔼.integrable (fun ω => (S ω : α) * (S ω : α)))
    {σ z ε t : α} (hσ : 0 < σ) (hz : 0 < z) (hε : 0 < ε) (hzε : z * z = (1 - ε) / ε)
    (hv : 𝔼.E (fun ω => (S ω : α) * (S ω : α)) = σ * σ + media 𝔼 S * media 𝔼 S)
    (ht : media 𝔼 S + z * σ ≤ t) : desborda 𝔼 S t ≤ ε := by
  classical
  have hεn : ε ≠ 0 := by grind
  have hzn : z ≠ 0 := by grind
  have hσn : σ ≠ 0 := by grind
  have hiz : 0 < 1 / z := by have := Field.IsOrdered.inv_pos_iff.mpr hz; grind
  have hs1 : ε * (z * z + 1) = 1 := by rw [hzε]; grind
  -- parábola que domina al indicador
  let m : α := media 𝔼 S
  let g : α := σ * (1 / z)
  let D : α := z * σ + g
  have hg : 0 < g := OrderedRing.mul_pos hσ hiz
  have hD : 0 < D := by have := OrderedRing.mul_pos hz hσ; grind
  have hDn : D ≠ 0 := by grind
  have hiD : 0 < 1 / D := by have := Field.IsOrdered.inv_pos_iff.mpr hD; grind
  let c : α := (1 / D) * (1 / D)
  have hc : 0 < c := OrderedRing.mul_pos hiD hiD
  have hcD : c * (D * D) = 1 := by show (1 / D) * (1 / D) * (D * D) = 1; grind
  have hp : ∀ ω, (if t < (S ω : α) then (1 : α) else 0)
      ≤ c * ((S ω : α) * (S ω : α)) + ((2 * c * (g - m)) * (S ω : α) + c * ((g - m) * (g - m))) := by
    intro ω
    have e : c * ((S ω : α) * (S ω : α)) + ((2 * c * (g - m)) * (S ω : α) + c * ((g - m) * (g - m)))
        = c * (((S ω : α) - m + g) * ((S ω : α) - m + g)) := by grind
    rw [e]
    by_cases h : t < (S ω : α)
    · rw [if_pos h]
      have h1 : D ≤ (S ω : α) - m + g := by
        have : m + z * σ ≤ t := ht
        show z * σ + g ≤ _; grind
      have h2 : D * D ≤ ((S ω : α) - m + g) * ((S ω : α) - m + g) := by
        have a1 := OrderedRing.mul_le_mul_of_nonneg_left h1 (show 0 ≤ D by grind)
        have a2 := OrderedRing.mul_le_mul_of_nonneg_right h1 (show 0 ≤ (S ω : α) - m + g by grind)
        grind
      have h3 := OrderedRing.mul_le_mul_of_nonneg_left h2 (show 0 ≤ c by grind)
      rw [hcD] at h3; exact h3
    · rw [if_neg h]
      have : 0 ≤ ((S ω : α) - m + g) ^ 2 := OrderedRing.sq_nonneg
      have := OrderedRing.mul_nonneg (show 0 ≤ c by grind) this
      grind
  have i3 := 𝔼.add_int (𝔼.mul_int (2 * c * (g - m)) hS) (𝔼.const_int (c * ((g - m) * (g - m))))
  have h := 𝔼.mono (ind_int (fun ω => t < (S ω : α))) (𝔼.add_int (𝔼.mul_int c hS2) i3) hp
  rw [𝔼.add_E (𝔼.mul_int c hS2) i3, 𝔼.add_E (𝔼.mul_int _ hS) (𝔼.const_int _), 𝔼.mul_E _ hS2, 𝔼.mul_E _ hS, 𝔼.const_E, hv] at h
  have hm : 𝔼.E (fun ω => (S ω : α)) = m := rfl
  have hm' : media 𝔼 S = m := rfl
  rw [hm, hm'] at h
  have hd : 𝔼.E (fun ω => if t < (S ω : α) then (1 : α) else 0) = desborda 𝔼 S t := by
    unfold desborda; congr
  rw [hd] at h
  have e2 : c * (σ * σ + m * m) + (2 * c * (g - m) * m + c * ((g - m) * (g - m))) = c * (σ * σ + g * g) := by grind
  rw [e2] at h
  -- c·(σ² + g²) = ε
  have hgz : g * z = σ := by show σ * (1 / z) * z = σ; grind
  have e3 : σ * σ + g * g = ε * (D * D) := by
    have : D = g * (z * z + 1) := by show z * σ + g = _; rw [← hgz]; grind
    rw [this, ← hgz]; grind
  rw [e3] at h
  have : c * (ε * (D * D)) = ε := by grind
  grind

/-- Las distribuciones finitas (casos con pesos que suman 1) son un ejemplo de esperanza. -/
def Esperanza.finita (l : List W) (w : W → α) (hw : ∀ a ∈ l, 0 ≤ w a) (h1 : suma l w = 1) : Esperanza α W where
  integrable := fun _ => True
  E := fun f => suma l (fun a => f a * w a)
  const_int := fun _ => trivial
  const_E := fun c => by rw [suma_mul, h1]; grind
  add_int := fun _ _ => trivial
  add_E := fun {f g} _ _ => by
    rw [← suma_add]; apply suma_congr; intro a _; grind
  mul_int := fun _ _ => trivial
  mul_E := fun {f} c _ => by
    rw [← suma_mul]; apply suma_congr; intro a _; grind
  dom := fun _ _ _ => trivial
  mono := fun {f g} _ _ h => suma_le (fun a ha => OrderedRing.mul_le_mul_of_nonneg_right (h a) (hw a ha))
end
end Ignorancia

/-
  Teorema 2 bis, punto 3: Π crece con la fuga λ. Une el proceso del teorema 2 con el cálculo del teorema 2 bis.
-/

namespace Ignorancia
section
variable {α : Type} [Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [OrderedRing α]
variable {X Y : Type}

/-- Una distribución con probabilidades no negativas. -/
def Buena (d : Dist α X) : Prop := ∀ t ∈ d, 0 ≤ t.1

theorem esp_mono {d : Dist α X} (hd : Buena d) {f g : X → α} (h : ∀ x, f x ≤ g x) : esp d f ≤ esp d g :=
  suma_le (fun t ht => OrderedRing.mul_le_mul_of_nonneg_left (h t.2) (hd t ht))

theorem buena_pura (x : X) : Buena (pura x : Dist α X) := by
  intro t ht; simp only [pura, List.mem_singleton] at ht; subst ht; show (0 : α) ≤ 1; grind

theorem buena_ata {d : Dist α X} {k : X → Dist α Y} (hd : Buena d) (hk : ∀ x, Buena (k x)) : Buena (ata d k) := by
  intro t ht
  simp only [ata, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨a, ha, b, hb, rfl⟩ := ht
  exact OrderedRing.mul_nonneg (hd a ha) (hk a.2 b hb)

theorem buena_fuga {lam : α} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {d : Dist α Nat} (hd : Buena d) : Buena (fuga lam d) := by
  apply buena_ata
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    cases ht with
    | inl h => subst h; exact h0
    | inr h => subst h; show 0 ≤ 1 - lam; grind
  · intro b; cases b
    · exact buena_pura 0
    · exact hd

theorem buena_copias {d : Dist α Nat} (hd : Buena d) (b : Nat) : Buena (copias b d) := by
  induction b with
  | zero => exact buena_pura 0
  | succ b ih => exact buena_ata hd (fun x => buena_ata ih (fun y => buena_pura _))

theorem buena_cierre {lam : α} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (β n : Nat) : Buena (cierre lam β n) := by
  induction n with
  | zero => exact buena_pura 1
  | succ n ih => exact buena_ata (buena_copias (buena_fuga h0 h1 ih) β) (fun t => buena_pura _)

/-- d' exige más que d: la media de toda función creciente es al menos igual. -/
def Menor (d d' : Dist α Nat) : Prop := ∀ f : Nat → α, (∀ x y, x ≤ y → f x ≤ f y) → esp d f ≤ esp d' f

theorem fuga_crece {lam lam' : α} (h0 : 0 ≤ lam) (h : lam ≤ lam') {d d' : Dist α Nat} (hd : Buena d) (hm : masa d = 1)
    (hdd : Menor d d') : Menor (fuga lam d) (fuga lam' d') := by
  intro f hf
  rw [fuga_esp, fuga_esp]
  have h1 := hdd f hf
  have h2 : f 0 ≤ esp d f := by
    have := esp_mono hd (f := fun _ => f 0) (g := f) (fun x => hf 0 x (Nat.zero_le x))
    rw [esp_const d (f 0) hm] at this; exact this
  have a := OrderedRing.mul_nonneg (show 0 ≤ lam' - lam by grind) (show 0 ≤ esp d f - f 0 by grind)
  have b := OrderedRing.mul_nonneg (show 0 ≤ lam' by grind) (show 0 ≤ esp d' f - esp d f by grind)
  grind

theorem copias_crece {d d' : Dist α Nat} (hd : Buena d) (hd' : Buena d') (h : Menor d d') (b : Nat) : Menor (copias b d) (copias b d') := by
  induction b with
  | zero => intro f _; simp only [copias, esp_pura]; grind
  | succ b ih =>
    intro f hf
    simp only [copias, esp_ata, esp_pura]
    -- primero se cambian las b copias y luego la que queda
    have h1 : esp d (fun x => esp (copias b d) (fun y => f (x + y))) ≤ esp d (fun x => esp (copias b d') (fun y => f (x + y))) :=
      esp_mono hd (fun x => ih _ (fun y y' hy => hf _ _ (by omega)))
    have h2 : esp d (fun x => esp (copias b d') (fun y => f (x + y))) ≤ esp d' (fun x => esp (copias b d') (fun y => f (x + y))) :=
      h _ (fun x x' hx => esp_mono (buena_copias hd' b) (fun y => hf _ _ (by omega)))
    exact Std.le_trans h1 h2

/-- Con más fuga, el cierre es mayor a cualquier profundidad. -/
theorem cierre_crece {lam lam' : α} (h0 : 0 ≤ lam) (h : lam ≤ lam') (h1 : lam' ≤ 1) (β n : Nat) :
    Menor (cierre lam β n) (cierre lam' β n) := by
  induction n with
  | zero => intro f _; simp only [cierre, esp_pura]; grind
  | succ n ih =>
    intro f hf
    simp only [cierre, esp_ata, esp_pura]
    have bl := buena_cierre h0 (show lam ≤ 1 by grind) β n
    have bl' := buena_cierre (show 0 ≤ lam' by grind) h1 β n
    exact copias_crece (buena_fuga h0 (by grind) bl) (buena_fuga (by grind) h1 bl')
      (fuga_crece h0 h bl (cierre_masa lam β n) ih) β _ (fun x y hxy => hf _ _ (by omega))

/-- La esperanza de una distribución finita con probabilidades no negativas que suman 1. -/
def Esperanza.deDist (d : Dist α Nat) (hd : Buena d) (hm : masa d = 1) : Esperanza α Nat where
  integrable := fun _ => True
  E := fun f => esp d f
  const_int := fun _ => trivial
  const_E := fun c => esp_const d c hm
  add_int := fun _ _ => trivial
  add_E := fun {f g} _ _ => esp_add d f g
  mul_int := fun _ _ => trivial
  mul_E := fun {f} c _ => esp_mul d c f
  dom := fun _ _ _ => trivial
  mono := fun _ _ h => esp_mono hd h

/-- Lo que exigen u interfaces con fuga λ, β insumos y n niveles. -/
def Esperanza.interfaces (lam : α) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (β n u : Nat) : Esperanza α Nat :=
  Esperanza.deDist (copias u (cierre lam β n)) (buena_copias (buena_cierre h0 h1 β n) u) (copias_masa (cierre_masa lam β n) u)

/-- Teorema 2 bis, punto 3: el coste de uso Π no baja cuando crece la fuga λ. -/
theorem pi_crece_con_lambda {lam lam' : α} (h0 : 0 ≤ lam) (h : lam ≤ lam') (h1 : lam' ≤ 1) (β n u : Nat) {Ω P P' : α} (hΩ : 1 ≤ Ω)
    (hP : EsPi (Esperanza.interfaces lam h0 (by grind) β n u) (fun s => s) Ω P)
    (hP' : EsPi (Esperanza.interfaces lam' (by grind) h1 β n u) (fun s => s) Ω P') : P ≤ P' := by
  obtain ⟨⟨y, hy, e⟩, _⟩ := hP'
  have hc := hP.2 y hy
  have hx : exceso (Esperanza.interfaces lam h0 (by grind) β n u) (fun s => s) y
      ≤ exceso (Esperanza.interfaces lam' (by grind) h1 β n u) (fun s => s) y := by
    show esp (copias u (cierre lam β n)) (fun s => pp ((s : α) - y)) ≤ esp (copias u (cierre lam' β n)) (fun s => pp ((s : α) - y))
    apply copias_crece (buena_cierre h0 (by grind) β n) (buena_cierre (by grind) h1 β n) (cierre_crece h0 h h1 β n) u
    intro s t hst
    have : (s : α) ≤ (t : α) := OrderedRing.natCast_le_natCast_of_le _ _ hst
    unfold pp; grind
  have := OrderedRing.mul_le_mul_of_nonneg_left hx (show 0 ≤ Ω by grind)
  rw [← e]; unfold coste at *; grind

/-- La media de lo que exigen u interfaces es u·Σ(λβ)^l, y con λβ < 1 no pasa de u/(1 − λβ). -/
theorem interfaces_media {lam : α} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (β n u : Nat) :
    media (Esperanza.interfaces lam h0 h1 β n u) (fun s => s) = (u : α) * suma (List.range (n + 1)) (fun l => (lam * (β : α)) ^ l) := by
  have := copias_med (cierre_masa lam β n) u
  rw [teorema2_media] at this; exact this

/-- Teorema 2 bis, punto 2, con el proceso del teorema 2: Π ≤ Ω·u/(1 − λβ) a cualquier profundidad. -/
theorem interfaces_cota {lam : α} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (β n u : Nat) (hx : lam * (β : α) < 1) {Ω P : α} (hΩ : 1 ≤ Ω)
    (hP : EsPi (Esperanza.interfaces lam h0 h1 β n u) (fun s => s) Ω P) : P ≤ Ω * ((u : α) / (1 - lam * (β : α))) := by
  have h := (teorema2bis_cotas (𝔼 := Esperanza.interfaces lam h0 h1 β n u) (S := fun s => s) trivial hΩ hP).2.1
  rw [interfaces_media, ← teorema2_media] at h
  have g := (teorema2_subcritico (i := (u : α)) β n h0 OrderedRing.natCast_nonneg hx).1
  have := OrderedRing.mul_le_mul_of_nonneg_left g (show 0 ≤ Ω by grind)
  exact Std.le_trans h this
end
end Ignorancia

/-
  Teorema 1, punto 4 (la cota se alcanza) y lema 1 (frontera mínima de la economía modular).
-/

namespace Ignorancia
section
variable {α : Type} [Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [OrderedRing α]

/-- Todos los pares (a, b) con a < z y b < m. -/
def pares (z m : Nat) : List (Nat × Nat) := (List.range z).flatMap (fun a => (List.range m).map (fun b => (a, b)))

theorem suma_flatMap {ι κ : Type} (l : List ι) (g : ι → List κ) (f : κ → α) :
    suma (l.flatMap g) f = suma l (fun a => suma (g a) f) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, suma_append, suma_cons, ih]

theorem suma_pares (z m : Nat) (f : Nat × Nat → α) :
    suma (pares z m) f = suma (List.range z) (fun a => suma (List.range m) (fun b => f (a, b))) := by
  unfold pares; rw [suma_flatMap]; apply suma_congr; intro a _; rw [suma_map]

theorem mem_pares {z m : Nat} {x : Nat × Nat} : x ∈ pares z m ↔ x.1 < z ∧ x.2 < m := by
  obtain ⟨a, b⟩ := x
  simp only [pares, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨a', h1, b', h2, rfl, rfl⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨a, h1, b, h2, rfl, rfl⟩

theorem suma_range_succ (n : Nat) (f : Nat → α) : suma (List.range (n + 1)) f = suma (List.range n) f + f n := by
  rw [List.range_succ, suma_append]; simp only [suma_cons, suma_nil]; grind

/-- Contar los iguales a x entre los menores que n. -/
theorem cuenta_igual (n x : Nat) : suma (List.range n) (fun y => (ind (decide (x = y)) : α)) = if x < n then 1 else 0 := by
  induction n with
  | zero => simp only [List.range_zero, suma_nil]; simp
  | succ n ih =>
    rw [suma_range_succ, ih]
    by_cases h : x = n
    · subst h; simp [ind]; grind
    · by_cases h2 : x < n
      · have : x < n + 1 := by omega
        simp [ind, h, h2, this]; grind
      · have : ¬ x < n + 1 := by omega
        simp [ind, h, h2, this]; grind

/-- El oficio t' es uno de los d primeros oficios distintos de t. -/
def entre (d t t' : Nat) : Bool := decide (t' ≠ t) && decide ((if t' < t then t' else t' - 1) < d)

theorem cuenta_entre (d t : Nat) (n : Nat) :
    suma (List.range n) (fun t' => (ind (entre d t t') : α)) = (((if n ≤ t then min n d else min (n - 1) d) : Nat) : α) := by
  induction n with
  | zero => simp only [List.range_zero, suma_nil]; simp [Semiring.natCast_zero]
  | succ n ih =>
    rw [suma_range_succ, ih]
    have e : (ind (entre d t n) : α) = ((if entre d t n then 1 else 0 : Nat) : α) := by
      cases entre d t n <;> simp [ind, Semiring.natCast_zero, Semiring.natCast_one]
    rw [e, ← Semiring.natCast_add]
    congr 1
    unfold entre
    by_cases h1 : n < t
    · have a1 : n ≤ t := by omega
      have a2 : n + 1 ≤ t := by omega
      have a3 : n ≠ t := by omega
      simp only [a1, a2, a3, h1, if_true, ne_eq, not_false_eq_true, decide_true, Bool.true_and, decide_eq_true_eq]
      split <;> omega
    · by_cases h2 : n = t
      · subst h2; simp; omega
      · have a1 : ¬ n ≤ t := by omega
        have a2 : ¬ n + 1 ≤ t := by omega
        simp only [a1, a2, h1, h2, if_false, ne_eq, not_false_eq_true, decide_true, Bool.true_and, decide_eq_true_eq]
        split <;> omega

theorem cuenta_oficios {d t z : Nat} (ht : t < z) (hd : d + 1 ≤ z) :
    suma (List.range z) (fun t' => (ind (entre d t t') : α)) = (d : α) := by
  rw [cuenta_entre]; congr 1
  have : ¬ z ≤ t := by omega
  simp only [this, if_false]; omega

/-- La técnica modular: z oficios de m saberes. El saber (t, i) necesita los demás saberes de su oficio y el producto (t', 0)
    de cada uno de los β oficios proveedores. -/
def insumoModular (β : Nat) (j j' : Nat × Nat) : Bool :=
  (decide (j.1 = j'.1) && decide (j.2 ≠ j'.2)) || (decide (j'.2 = 0) && entre β j.1 j'.1)

/-- La economía modular: ρ personas por oficio; cada una posee su oficio entero y usa los productos de β proveedores y otros c. -/
def modular (z m ρ β c : Nat) : Asignacion (Nat × Nat) (Nat × Nat) where
  personas := pares z ρ
  saberes := pares z m
  posee := fun p j => decide (p.1 = j.1)
  usa := fun p j => decide (j.2 = 0) && entre (β + c) p.1 j.1

theorem suma_primero {m : Nat} (hm : 1 ≤ m) (b : Bool) :
    suma (List.range m) (fun i => (ind (decide (i = 0) && b) : α)) = ind b := by
  have : ∀ i ∈ List.range m, (ind (decide (i = 0) && b) : α) = ind b * ind (decide (0 = i)) := by
    intro i _; by_cases h : i = 0
    · subst h; cases b <;> simp [ind] <;> grind
    · have h' : ¬ 0 = i := by omega
      simp [ind, h, h']; grind
  rw [suma_congr this, suma_mul, cuenta_igual]
  have : 0 < m := by omega
  simp only [this, if_true]; grind

theorem requerido_modular {z m ρ β c : Nat} {t q t' i' : Nat} (ht : t < z) (hm : 1 ≤ m) (hne : t' ≠ t) :
    (modular z m ρ β c).requerido (insumoModular β) (t, q) (t', i') = (decide (i' = 0) && entre β t t') := by
  apply Bool.eq_iff_iff.mpr
  simp only [Asignacion.requerido, modular, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, insumoModular, Bool.or_eq_true]
  constructor
  · rintro ⟨⟨a, b⟩, _, h1, h2⟩
    simp only at h1 h2
    subst h1
    cases h2 with
    | inl h => exact absurd h.1.symm hne
    | inr h => exact h
  · intro h
    exact ⟨(t, 0), mem_pares.mpr ⟨ht, by omega⟩, rfl, Or.inr h⟩

/-- Teorema 1, punto 4 (alcanzabilidad). La economía modular es viable y alcanza la cota K* con φ = β/m y k = m + ι·(β + c),
    siempre que haya al menos β + c + 1 oficios. -/
theorem teorema1_alcanzable (z m ρ β c : Nat) (hz : β + c + 1 ≤ z) (hm : 1 ≤ m) (hρ : 1 ≤ ρ) {ι : α} (hι : 0 ≤ ι) :
    let A := modular z m ρ β c
    let k : α := (m : α) + ι * ((β : α) + (c : α))
    let φ : α := (β : α) / (m : α)
    A.V1 ι k ∧ A.V2 (ρ : α) ∧ A.V3 (insumoModular β) ∧ A.V4 (insumoModular β) (c : α)
    ∧ suma A.personas (fun p => (A.b (insumoModular β) p : α)) = φ * suma A.personas (fun p => A.s p)
    ∧ A.K = (A.N / (ρ : α)) * ((k - ι * (c : α)) / (1 + ι * φ))
    ∧ A.K = (A.N / (ρ : α)) * (k - ι * ((β : α) + (c : α))) := by
  intro A k φ
  have hmpos : (0 : α) < (m : α) := OrderedRing.pos_natCast_of_pos _ (by omega)
  have hρpos : (0 : α) < (ρ : α) := OrderedRing.pos_natCast_of_pos _ (by omega)
  have hβ0 : (0 : α) ≤ (β : α) := OrderedRing.natCast_nonneg
  -- s(p) = m
  have hs : ∀ p ∈ A.personas, (A.s p : α) = (m : α) := by
    intro p hp
    have hp1 := (mem_pares.mp hp).1
    show suma (pares z m) (fun j => (ind (decide (p.1 = j.1)) : α)) = _
    rw [suma_pares]
    have : ∀ a ∈ List.range z, suma (List.range m) (fun _ => (ind (decide (p.1 = a)) : α)) = (m : α) * ind (decide (p.1 = a)) := by
      intro a _; rw [suma_const, List.length_range]
    rw [suma_congr this, suma_mul, cuenta_igual]; simp only [hp1, if_true]; grind
  -- u(p) = β + c
  have hu : ∀ p ∈ A.personas, (A.u p : α) = (β : α) + (c : α) := by
    intro p hp
    have hp1 := (mem_pares.mp hp).1
    show suma (pares z m) (fun j => (ind (decide (j.2 = 0) && entre (β + c) p.1 j.1) : α)) = _
    rw [suma_pares, suma_congr (fun a _ => suma_primero hm (entre (β + c) p.1 a)), cuenta_oficios hp1 hz, Semiring.natCast_add]
  -- |∂S(p)| = β
  have hfr : ∀ p ∈ A.personas, ∀ j ∈ A.saberes, A.frontera (insumoModular β) p j = (decide (j.2 = 0) && entre β p.1 j.1) := by
    rintro ⟨t, q⟩ hp ⟨t', i'⟩ _
    have hp1 : t < z := (mem_pares.mp hp).1
    by_cases h : t' = t
    · subst h
      have h1 : A.posee (t', q) (t', i') = true := by simp [A, modular]
      have h2 : entre β t' t' = false := by simp [entre]
      simp only [Asignacion.frontera, h1, h2]; simp
    · have h1 : A.posee (t, q) (t', i') = false := by
        have : ¬ t = t' := fun e => h e.symm
        simp [A, modular, this]
      have h2 : A.requerido (insumoModular β) (t, q) (t', i') = _ := requerido_modular hp1 hm h
      simp only [Asignacion.frontera, h1, h2]; simp
  have hb : ∀ p ∈ A.personas, (A.b (insumoModular β) p : α) = (β : α) := by
    intro p hp
    have hp1 := (mem_pares.mp hp).1
    have e : A.b (insumoModular β) p = suma A.saberes (fun j => (ind (decide (j.2 = 0) && entre β p.1 j.1) : α)) := by
      unfold Asignacion.b; apply suma_congr; intro j hj; rw [hfr p hp j hj]
    rw [e]
    show suma (pares z m) _ = _
    rw [suma_pares, suma_congr (fun a _ => suma_primero hm (entre β p.1 a)), cuenta_oficios hp1 (by omega)]
  have hentre : ∀ t t', entre β t t' = true → entre (β + c) t t' = true := by
    intro t t' h; simp only [entre, Bool.and_eq_true, decide_eq_true_eq] at h ⊢; exact ⟨h.1, by omega⟩
  have hN : (A.N : α) = (z : α) * (ρ : α) := by
    have : (A.N : α) = suma (pares z ρ) (fun _ => (1 : α)) := by rw [suma_const]; show ((pares z ρ).length : α) = _; grind
    rw [this, suma_pares]
    have : ∀ a ∈ List.range z, suma (List.range ρ) (fun _ => (1 : α)) = (ρ : α) := by
      intro a _; rw [suma_const, List.length_range]; grind
    rw [suma_congr this, suma_const, List.length_range]
  have hK : (A.K : α) = (z : α) * (m : α) := by
    have : (A.K : α) = suma (pares z m) (fun _ => (1 : α)) := by rw [suma_const]; show ((pares z m).length : α) = _; grind
    rw [this, suma_pares]
    have : ∀ a ∈ List.range z, suma (List.range m) (fun _ => (1 : α)) = (m : α) := by
      intro a _; rw [suma_const, List.length_range]; grind
    rw [suma_congr this, suma_const, List.length_range]
  have hmn : (m : α) ≠ 0 := by grind
  have hρn : (ρ : α) ≠ 0 := by grind
  have hφ0 : 0 ≤ φ := by
    apply le_div_de hmpos; grind
  have hden : 0 < 1 + ι * φ := by have := OrderedRing.mul_nonneg hι hφ0; grind
  have hφm : φ * (m : α) = (β : α) := by show (β : α) / (m : α) * (m : α) = _; grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; rw [hs p hp, hu p hp]; show _ ≤ (m : α) + ι * ((β : α) + (c : α)); grind
  · intro j hj
    have hj1 := (mem_pares.mp hj).1
    have : (A.r j : α) = (ρ : α) := by
      show suma (pares z ρ) (fun p => (ind (decide (p.1 = j.1)) : α)) = _
      rw [suma_pares]
      have : ∀ a ∈ List.range z, suma (List.range ρ) (fun _ => (ind (decide (a = j.1)) : α)) = (ρ : α) * ind (decide (j.1 = a)) := by
        intro a _; rw [suma_const, List.length_range]
        congr 2; simp only [decide_eq_decide]; exact ⟨fun h => h.symm, fun h => h.symm⟩
      rw [suma_congr this, suma_mul, cuenta_igual]; simp only [hj1, if_true]; grind
    rw [this]; grind
  · rintro ⟨t, q⟩ _ ⟨a, b⟩ _ hpj ⟨t', i'⟩ _ hji
    simp only [A, modular, decide_eq_true_eq] at hpj
    subst hpj
    simp only [insumoModular, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hji
    cases hji with
    | inl h => left; simp only [A, modular, decide_eq_true_eq]; exact h.1
    | inr h => right; simp only [A, modular, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h.1, hentre _ _ h.2⟩
  · intro p hp
    -- usar sin necesitar = usar menos frontera
    have e : suma A.saberes (fun i => (ind (A.usa p i && !(A.requerido (insumoModular β) p i)) : α)) = A.u p - A.b (insumoModular β) p := by
      unfold Asignacion.u Asignacion.b
      rw [← suma_sub]; apply suma_congr
      rintro ⟨t', i'⟩ hj
      have hp1 := (mem_pares.mp hp).1
      rw [hfr p hp _ hj]
      by_cases h : t' = p.1
      · have h2 : ∀ d, entre d p.1 t' = false := by intro d; simp [entre, h]
        have h3 : A.usa p (t', i') = false := by simp [A, modular, h2]
        simp only [h3, h2]; simp [ind]; grind
      · have hr : A.requerido (insumoModular β) p (t', i') = (decide (i' = 0) && entre β p.1 t') := requerido_modular hp1 hm h
        rw [hr]
        have hus : A.usa p (t', i') = (decide (i' = 0) && entre (β + c) p.1 t') := rfl
        rw [hus]
        have := hentre p.1 t'
        cases h1 : decide (i' = 0) <;> cases h2 : entre β p.1 t' <;> cases h3 : entre (β + c) p.1 t' <;>
          simp [h2, h3] at this <;> simp [ind] <;> grind
    rw [e, hu p hp, hb p hp]; grind
  · rw [suma_congr hb, suma_congr hs, suma_const, suma_const]; grind
  · rw [hK, hN]
    have e1 : k - ι * (c : α) = (m : α) * (1 + ι * φ) := by
      show (m : α) + ι * ((β : α) + (c : α)) - ι * (c : α) = _
      have : (m : α) * (1 + ι * φ) = (m : α) + ι * (φ * (m : α)) := by grind
      rw [this, hφm]; grind
    rw [e1]
    have : 1 + ι * φ ≠ 0 := by grind
    have e2 : (m : α) * (1 + ι * φ) / (1 + ι * φ) = (m : α) := by grind
    rw [e2]; grind
  · rw [hK, hN]
    have e1 : k - ι * ((β : α) + (c : α)) = (m : α) := by show (m : α) + _ - _ = _; grind
    rw [e1]; grind
/-- Cota de la frontera de un conjunto cualquiera de saberes de la técnica modular: si toca x oficios,
    |∂S| ≥ x·m − |S| + β − x + 1. -/
theorem frontera_modular {z m β : Nat} (hz : β + 1 ≤ z) (hm : 1 ≤ m) (T : Nat × Nat → Bool)
    (hT : ∃ j ∈ pares z m, T j = true) :
    ∃ x : Nat, 1 ≤ x
      ∧ suma (pares z m) (fun j => (ind (T j) : α)) ≤ (x : α) * (m : α)
      ∧ (x : α) * (m : α) - suma (pares z m) (fun j => (ind (T j) : α)) + (β : α) - (x : α) + 1
          ≤ suma (pares z m) (fun j => (ind ((pares z m).any (fun j' => T j' && insumoModular β j' j) && !(T j)) : α)) := by
  obtain ⟨⟨t0, i0⟩, hj0, hT0⟩ := hT
  have ht0 : t0 < z := (mem_pares.mp hj0).1
  -- oficios tocados
  let toca : Nat → Bool := fun t => (List.range m).any (fun i => T (t, i))
  have htoca : ∀ t i, i < m → T (t, i) = true → toca t = true := by
    intro t i hi h; simp only [toca, List.any_eq_true, List.mem_range]; exact ⟨i, hi, h⟩
  have h0 : toca t0 = true := htoca t0 i0 (mem_pares.mp hj0).2 hT0
  let x : Nat := (List.range z).countP toca
  have hx : suma (List.range z) (fun t => (ind (toca t) : α)) = (x : α) := by
    show _ = ((List.countP toca (List.range z) : Nat) : α)
    generalize List.range z = l
    induction l with
    | nil => simp only [suma_nil, List.countP_nil, Semiring.natCast_zero]
    | cons a l ih =>
      simp only [suma_cons, ih, List.countP_cons, Semiring.natCast_add]
      cases toca a <;> simp [ind, Semiring.natCast_zero, Semiring.natCast_one] <;> grind
  have hx1 : 1 ≤ x := List.countP_pos_iff.mpr ⟨t0, List.mem_range.mpr ht0, h0⟩
  have hS : suma (pares z m) (fun j => (ind (T j) : α)) ≤ suma (pares z m) (fun j => ind (toca j.1)) := by
    apply suma_le; rintro ⟨t, i⟩ hj
    have := htoca t i (mem_pares.mp hj).2
    cases h1 : T (t, i) <;> cases h2 : toca t <;> simp [h1, h2] at this <;> simp [ind] <;> grind
  have hxm : suma (pares z m) (fun j => (ind (toca j.1) : α)) = (x : α) * (m : α) := by
    rw [suma_pares]
    have : ∀ a ∈ List.range z, suma (List.range m) (fun _ => (ind (toca a) : α)) = (m : α) * ind (toca a) := by
      intro a _; rw [suma_const, List.length_range]
    rw [suma_congr this, suma_mul, hx]; grind
  refine ⟨x, hx1, by rw [← hxm]; exact hS, ?_⟩
  -- la frontera contiene lo que falta de los oficios tocados y los productos de los proveedores no tocados de t0
  have cota : suma (pares z m) (fun j => (ind (toca j.1) : α) - ind (T j) + ind (decide (j.2 = 0) && (entre β t0 j.1 && !(toca j.1))))
      ≤ suma (pares z m) (fun j => (ind ((pares z m).any (fun j' => T j' && insumoModular β j' j) && !(T j)) : α)) := by
    apply suma_le; rintro ⟨t, i⟩ hj
    obtain ⟨ht, hi⟩ := mem_pares.mp hj
    simp only at ht hi
    have hT1 := htoca t i hi
    -- si el oficio está tocado y falta el saber, es insumo de alguno que está
    have a1 : toca t = true → T (t, i) = false → (pares z m).any (fun j' => T j' && insumoModular β j' (t, i)) = true := by
      intro h1 h2
      simp only [toca, List.any_eq_true, List.mem_range] at h1
      obtain ⟨i', hi', hT'⟩ := h1
      have hne : i' ≠ i := by intro e; subst e; rw [h2] at hT'; cases hT'
      simp only [List.any_eq_true, Bool.and_eq_true]
      exact ⟨(t, i'), mem_pares.mpr ⟨ht, hi'⟩, hT', by simp [insumoModular, hne]⟩
    have a2 : i = 0 → entre β t0 t = true → (pares z m).any (fun j' => T j' && insumoModular β j' (t, i)) = true := by
      intro h1 h2; subst h1
      simp only [List.any_eq_true, Bool.and_eq_true]
      exact ⟨(t0, i0), hj0, hT0, by simp [insumoModular, h2]⟩
    have a3 : decide (i = 0) = true → entre β t0 t = true →
        (pares z m).any (fun j' => T j' && insumoModular β j' (t, i)) = true := fun h => a2 (of_decide_eq_true h)
    clear a2
    simp only
    revert hT1 a1 a3
    generalize (pares z m).any (fun j' => T j' && insumoModular β j' (t, i)) = v
    generalize toca t = b1
    generalize T (t, i) = b2
    generalize decide (i = 0) = b3
    generalize entre β t0 t = b4
    cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases v <;> simp [ind] <;> grind
  have parte : suma (pares z m) (fun j => (ind (toca j.1) : α) - ind (T j) + ind (decide (j.2 = 0) && (entre β t0 j.1 && !(toca j.1))))
      = (x : α) * (m : α) - suma (pares z m) (fun j => (ind (T j) : α))
        + suma (List.range z) (fun t => (ind (entre β t0 t && !(toca t)) : α)) := by
    rw [suma_add, suma_sub, hxm]; congr 1
    rw [suma_pares, suma_congr (fun a _ => suma_primero hm (entre β t0 a && !(toca a)))]
  -- como mucho x − 1 proveedores de t0 están tocados
  have prov : (β : α) - (x : α) + 1 ≤ suma (List.range z) (fun t => (ind (entre β t0 t && !(toca t)) : α)) := by
    have h1 : suma (List.range z) (fun t => (ind (entre β t0 t) : α) - ind (toca t) + ind (decide (t0 = t)))
        ≤ suma (List.range z) (fun t => (ind (entre β t0 t && !(toca t)) : α)) := by
      apply suma_le; intro t _
      by_cases e : t0 = t
      · subst e
        have : entre β t0 t0 = false := by simp [entre]
        simp [this, h0, ind]; grind
      · cases h3 : entre β t0 t <;> cases h4 : toca t <;> simp [ind, e] <;> grind
    rw [suma_add, suma_sub, cuenta_oficios ht0 hz, hx, cuenta_igual] at h1
    simp only [ht0, if_true] at h1; exact h1
  rw [parte] at cota
  grind

/-- Lema 1 (frontera mínima). Si m·(m − 1) ≥ (k − m)·(m + β), todo conjunto no vacío de k saberes como máximo
    cumple |∂S| ≥ (β/m)·|S|. -/
theorem lema1 {z m β : Nat} {k : α} (hz : β + 1 ≤ z) (hm : 1 ≤ m) (T : Nat × Nat → Bool)
    (hT : ∃ j ∈ pares z m, T j = true) (hk : suma (pares z m) (fun j => (ind (T j) : α)) ≤ k)
    (hc : (k - (m : α)) * ((m : α) + (β : α)) ≤ (m : α) * ((m : α) - 1)) :
    (β : α) / (m : α) * suma (pares z m) (fun j => (ind (T j) : α))
      ≤ suma (pares z m) (fun j => (ind ((pares z m).any (fun j' => T j' && insumoModular β j' j) && !(T j)) : α)) := by
  obtain ⟨x, hx1, hxm, hfr⟩ := frontera_modular (α := α) hz hm T hT
  have hS0 : (0 : α) ≤ suma (pares z m) (fun j => (ind (T j) : α)) := suma_nonneg (fun _ _ => ind_nonneg _)
  refine Std.le_trans ?_ hfr
  clear hfr
  generalize suma (pares z m) (fun j => (ind (T j) : α)) = s at *
  have hmpos : (0 : α) < (m : α) := OrderedRing.pos_natCast_of_pos _ (by omega)
  have hm1 : (1 : α) ≤ (m : α) := by
    have := OrderedRing.natCast_le_natCast_of_le (R := α) _ _ hm; rw [Semiring.natCast_one] at this; exact this
  have hβ0 : (0 : α) ≤ (β : α) := OrderedRing.natCast_nonneg
  have hmn : (m : α) ≠ 0 := by grind
  have e : (β : α) / (m : α) * s = ((β : α) * s) / (m : α) := by grind
  rw [e]; apply div_le_de hmpos
  have hmβ : 0 ≤ (m : α) + (β : α) := by grind
  by_cases h1 : x = 1
  · subst h1
    rw [Semiring.natCast_one] at hxm ⊢
    have := OrderedRing.mul_le_mul_of_nonneg_right (show s ≤ (m : α) by grind) hmβ
    grind
  · have hx2 : (2 : α) ≤ (x : α) := by
      have := OrderedRing.natCast_le_natCast_of_le (R := α) 2 x (by omega)
      have e2 : ((2 : Nat) : α) = 2 := by rw [show (2 : Nat) = 1 + 1 from rfl, Semiring.natCast_add, Semiring.natCast_one]; grind
      rw [e2] at this; exact this
    have h3 := OrderedRing.mul_nonneg (show 0 ≤ (x : α) - 2 by grind) (show 0 ≤ (m : α) - 1 by grind)
    have h4 := OrderedRing.mul_le_mul_of_nonneg_right h3 (show 0 ≤ (m : α) by grind)
    have h5 := OrderedRing.mul_le_mul_of_nonneg_right hk hmβ
    grind

/-- Lema 1, consecuencia: con esa técnica, ninguna asignación viable tiene frontera media menor que β/m. -/
theorem lema1_asignacion {P : Type} {z m β : Nat} {ι k φ : α} (hι : 0 ≤ ι) (hz : β + 1 ≤ z) (hm : 1 ≤ m)
    (A : Asignacion P (Nat × Nat)) (hA : A.saberes = pares z m) (h1 : A.V1 ι k)
    (hφ : suma A.personas (fun p => (A.b (insumoModular β) p : α)) = φ * suma A.personas (fun p => A.s p))
    (hs : 0 < suma A.personas (fun p => (A.s p : α)))
    (hc : (k - (m : α)) * ((m : α) + (β : α)) ≤ (m : α) * ((m : α) - 1)) : (β : α) / (m : α) ≤ φ := by
  have h : suma A.personas (fun p => (β : α) / (m : α) * A.s p) ≤ suma A.personas (fun p => (A.b (insumoModular β) p : α)) := by
    apply suma_le; intro p hp
    have hsk : (A.s p : α) ≤ k := by
      have a1 := h1 p hp; have a2 := OrderedRing.mul_nonneg hι (A.u_nonneg (α := α) p); grind
    by_cases hex : ∃ j ∈ pares z m, A.posee p j = true
    · have := lema1 hz hm (A.posee p) hex (by unfold Asignacion.s at hsk; rw [hA] at hsk; exact hsk) hc
      unfold Asignacion.s Asignacion.b Asignacion.frontera Asignacion.requerido; rw [hA]; exact this
    · have : (A.s p : α) = 0 := by
        unfold Asignacion.s; rw [hA, ← suma_cero (α := α) (pares z m)]; apply suma_congr; intro j hj
        cases h : A.posee p j with
        | false => rfl
        | true => exact absurd ⟨j, hj, h⟩ hex
      rw [this]
      have : 0 ≤ (A.b (insumoModular β) p : α) := suma_nonneg (fun _ _ => ind_nonneg _)
      grind
  rw [suma_mul, hφ] at h
  exact (Field.IsOrdered.mul_le_mul_iff_of_pos_right hs).mp h
end
end Ignorancia

/-
  Entropía de Shannon en espacios finitos, sin suponer ninguna desigualdad: se demuestran todas.
  Del logaritmo solo se usa que convierte productos en sumas y que no pasa de su recta tangente en 1.
-/

namespace Ignorancia
section
variable {α : Type} [Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [OrderedRing α]

/-- Lo cumplen el logaritmo natural (c = 1) y el logaritmo en base 2 (c = 1/ln 2). -/
structure EsLog (lg : α → α) (c : α) : Prop where
  pos : 0 < c
  mul : ∀ {x y : α}, 0 < x → 0 < y → lg (x * y) = lg x + lg y
  tan : ∀ {x : α}, 0 < x → lg x ≤ c * (x - 1)

/-- Vale x si se cumple A y 0 si no. -/
noncomputable def si (A : Prop) (x : α) : α := by classical exact if A then x else 0
theorem si_pos {A : Prop} (h : A) (x : α) : si A x = x := by unfold si; simp [h]
theorem si_neg {A : Prop} (h : ¬ A) (x : α) : si A x = 0 := by unfold si; simp [h]
theorem si_nonneg {A : Prop} {x : α} (h : 0 ≤ x) : 0 ≤ si A x := by unfold si; grind
theorem si_mul (A : Prop) (x y : α) : si A (x * y) = si A x * y := by unfold si; grind
theorem si_congr {A B : Prop} (h : A ↔ B) (x : α) : si A x = si B x := by rw [propext h]

theorem inv_nonneg' {x : α} (h : 0 ≤ x) : 0 ≤ x⁻¹ := Field.IsOrdered.inv_nonneg_iff.mpr h
theorem inv_pos' {x : α} (h : 0 < x) : 0 < x⁻¹ := Field.IsOrdered.inv_pos_iff.mpr h

variable {lg : α → α} {c : α}
theorem lg_uno (h : EsLog lg c) : lg 1 = 0 := by
  have := h.mul (x := 1) (y := 1) (by grind) (by grind)
  have e : (1 : α) * 1 = 1 := by grind
  rw [e] at this; grind
theorem lg_mono (h : EsLog lg c) {x y : α} (hx : 0 < x) (hxy : x ≤ y) : lg x ≤ lg y := by
  have hy : 0 < y := by grind
  have hq : 0 < x * y⁻¹ := OrderedRing.mul_pos hx (inv_pos' hy)
  have h1 := h.mul hq hy
  have hne : y ≠ 0 := by grind
  have e : x * y⁻¹ * y = x := by grind
  rw [e] at h1
  have h2 := h.tan hq
  have h3 : x * y⁻¹ ≤ 1 := by
    have := OrderedRing.mul_le_mul_of_nonneg_right hxy (inv_nonneg' (show 0 ≤ y by grind)); grind
  have h4 := OrderedRing.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ c from (by have := h.pos; grind)) (show x * y⁻¹ - 1 ≤ 0 by grind)
  grind
theorem lg_nonneg (h : EsLog lg c) {x : α} (hx : 1 ≤ x) : 0 ≤ lg x := by
  have := lg_mono h (show (0 : α) < 1 by grind) hx; rw [lg_uno h] at this; exact this

/-- Espacio de probabilidad finito: casos con pesos no negativos que suman 1. -/
structure Espacio (α : Type) [Field α] [LE α] (W : Type) where
  casos : List W
  w : W → α
  nonneg : ∀ a ∈ casos, 0 ≤ w a
  total : suma casos w = 1

namespace Espacio
variable {W : Type} (S : Espacio α W)
variable {A B C T : Type}

/-- Probabilidad de un suceso. -/
noncomputable def P (Q : W → Prop) : α := suma S.casos (fun a => si (Q a) (S.w a))
/-- Probabilidad del valor que la variable X toma en el caso ω. -/
noncomputable def p (X : W → A) (ω : W) : α := S.P (fun a => X a = X ω)
/-- Entropía de Shannon: valor medio de −lg de la probabilidad de lo que ocurre. -/
noncomputable def H (lg : α → α) (X : W → A) : α := - suma S.casos (fun ω => S.w ω * lg (S.p X ω))

theorem p_nonneg (X : W → A) (ω : W) : 0 ≤ S.p X ω := suma_nonneg (fun a ha => si_nonneg (S.nonneg a ha))
theorem p_pos (X : W → A) {ω : W} (hω : ω ∈ S.casos) (hw : 0 < S.w ω) : 0 < S.p X ω := by
  have := le_suma_de_mem (l := S.casos) (f := fun a => si (X a = X ω) (S.w a)) (fun a ha => si_nonneg (S.nonneg a ha)) hω
  simp only [si_pos] at this
  have e : S.p X ω = suma S.casos (fun a => si (X a = X ω) (S.w a)) := rfl
  rw [e]; grind
theorem p_le {X : W → A} {Y : W → B} {ω : W} (h : ∀ a, Y a = Y ω → X a = X ω) : S.p Y ω ≤ S.p X ω := by
  apply suma_le; intro a ha
  have hn := S.nonneg a ha
  by_cases h1 : Y a = Y ω
  · rw [si_pos h1, si_pos (h a h1)]; grind
  · rw [si_neg h1]; exact si_nonneg hn
theorem p_congr {X : W → A} {Y : W → B} {ω : W} (h : ∀ a, X a = X ω ↔ Y a = Y ω) : S.p X ω = S.p Y ω := by
  apply suma_congr; intro a _; exact si_congr (h a) _

theorem p_val (X : W → A) {ω ω0 : W} (h : X ω = X ω0) : S.p X ω = S.p X ω0 := by unfold p; rw [h]

/-- Dos variables que se determinan una a otra tienen la misma entropía. -/
theorem H_congr {X : W → A} {Y : W → B} (h : ∀ a b, X a = X b ↔ Y a = Y b) : S.H lg X = S.H lg Y := by
  unfold H; congr 1; apply suma_congr; intro ω _; rw [S.p_congr (fun a => h a ω)]

/-- Quien determina a otra variable no tiene menos entropía. -/
theorem H_mono (hl : EsLog lg c) {X : W → A} {Y : W → B} (h : ∀ a b, Y a = Y b → X a = X b) : S.H lg X ≤ S.H lg Y := by
  unfold H
  have : suma S.casos (fun ω => S.w ω * lg (S.p Y ω)) ≤ suma S.casos (fun ω => S.w ω * lg (S.p X ω)) := by
    apply suma_le; intro ω hω
    have hn := S.nonneg ω hω
    by_cases hw : S.w ω = 0
    · rw [hw]; grind
    · exact OrderedRing.mul_le_mul_of_nonneg_left (lg_mono hl (S.p_pos Y hω (by grind)) (S.p_le (fun a => h a ω))) hn
  grind

/-- Paso común: si la media de q no pasa de 1, la media de lg q no pasa de 0. -/
theorem media_lg_le (hl : EsLog lg c) {q : W → α} (hq : ∀ ω ∈ S.casos, 0 < S.w ω → 0 < q ω)
    (h1 : suma S.casos (fun ω => S.w ω * q ω) ≤ 1) : suma S.casos (fun ω => S.w ω * lg (q ω)) ≤ 0 := by
  have h : suma S.casos (fun ω => S.w ω * lg (q ω)) ≤ suma S.casos (fun ω => c * (S.w ω * q ω) - c * S.w ω) := by
    apply suma_le; intro ω hω
    have hn := S.nonneg ω hω
    by_cases hw : S.w ω = 0
    · rw [hw]; grind
    · have := OrderedRing.mul_le_mul_of_nonneg_left (hl.tan (hq ω hω (by grind))) hn; grind
  rw [suma_sub, suma_mul, suma_mul, S.total] at h
  have := OrderedRing.mul_le_mul_of_nonneg_left h1 (show 0 ≤ c from (by have := hl.pos; grind))
  grind

/-- Suma, sobre los casos que coinciden con un valor de T, de peso entre probabilidad: es 1 como máximo. -/
theorem suma_grupo (T' : W → T) (Q : W → Prop) (z : α) (hz : 0 ≤ z) (g : W → α)
    (hQ : ∀ ω0 ∈ S.casos, Q ω0 → (∀ ω, Q ω ↔ T' ω = T' ω0) ∧ ∀ ω, Q ω → g ω = (S.p T' ω)⁻¹ * z) :
    suma S.casos (fun ω => si (Q ω) (S.w ω * g ω)) ≤ z := by
  by_cases hex : ∃ ω0, ω0 ∈ S.casos ∧ Q ω0
  · obtain ⟨ω0, h0, hq0⟩ := hex
    obtain ⟨hiff, hg⟩ := hQ ω0 h0 hq0
    have e : suma S.casos (fun ω => si (Q ω) (S.w ω * g ω))
        = suma S.casos (fun ω => ((S.p T' ω0)⁻¹ * z) * si (T' ω = T' ω0) (S.w ω)) := by
      apply suma_congr; intro ω _
      by_cases hq : Q ω
      · have ht := (hiff ω).mp hq
        have hp : S.p T' ω = S.p T' ω0 := S.p_val T' ht
        rw [si_pos hq, si_pos ht, hg ω hq, hp]; grind
      · have ht : ¬ T' ω = T' ω0 := fun h => hq ((hiff ω).mpr h)
        rw [si_neg hq, si_neg ht]; grind
    rw [e, suma_mul]
    have ep : suma S.casos (fun ω => si (T' ω = T' ω0) (S.w ω)) = S.p T' ω0 := rfl
    rw [ep]
    by_cases hp : S.p T' ω0 = 0
    · rw [hp]; grind
    · have : (S.p T' ω0)⁻¹ * z * S.p T' ω0 = z := by grind
      rw [this]; grind
  · have e : suma S.casos (fun ω => si (Q ω) (S.w ω * g ω)) = 0 := by
      rw [← suma_cero (α := α) S.casos]; apply suma_congr; intro ω hω
      exact si_neg (fun h => hex ⟨ω, hω, h⟩) _
    rw [e]; exact hz

/-- Submodularidad: H(X,Y,Z) + H(Z) ≤ H(X,Z) + H(Y,Z). Equivale a que condicionar no aumenta la entropía. -/
theorem H_submod (hl : EsLog lg c) (X : W → A) (Y : W → B) (Z : W → C) :
    S.H lg (fun ω => (X ω, Y ω, Z ω)) + S.H lg Z ≤ S.H lg (fun ω => (X ω, Z ω)) + S.H lg (fun ω => (Y ω, Z ω)) := by
  let a : W → α := S.p (fun ω => (X ω, Z ω))
  let b : W → α := S.p (fun ω => (Y ω, Z ω))
  let d : W → α := S.p (fun ω => (X ω, Y ω, Z ω))
  let e : W → α := S.p Z
  have pa : ∀ ω ∈ S.casos, 0 < S.w ω → 0 < a ω := fun ω h1 h2 => S.p_pos _ h1 h2
  have pb : ∀ ω ∈ S.casos, 0 < S.w ω → 0 < b ω := fun ω h1 h2 => S.p_pos _ h1 h2
  have pd : ∀ ω ∈ S.casos, 0 < S.w ω → 0 < d ω := fun ω h1 h2 => S.p_pos _ h1 h2
  have pe : ∀ ω ∈ S.casos, 0 < S.w ω → 0 < e ω := fun ω h1 h2 => S.p_pos _ h1 h2
  let q : W → α := fun ω => a ω * b ω * ((d ω)⁻¹ * (e ω)⁻¹)
  -- la media de q no pasa de 1
  have hq1 : suma S.casos (fun ω => S.w ω * q ω) ≤ 1 := by
    have e1 : suma S.casos (fun ω => S.w ω * q ω)
        = suma S.casos (fun s => suma S.casos (fun t => S.w s * S.w t *
            suma S.casos (fun ω => si ((X s, Z s) = (X ω, Z ω) ∧ (Y t, Z t) = (Y ω, Z ω)) (S.w ω * ((d ω)⁻¹ * (e ω)⁻¹))))) := by
      have e2 : ∀ ω, S.w ω * q ω = suma S.casos (fun s => suma S.casos (fun t => S.w s * S.w t *
          si ((X s, Z s) = (X ω, Z ω) ∧ (Y t, Z t) = (Y ω, Z ω)) (S.w ω * ((d ω)⁻¹ * (e ω)⁻¹)))) := by
        intro ω
        have ea : a ω = suma S.casos (fun s => si ((X s, Z s) = (X ω, Z ω)) (S.w s)) := rfl
        have eb : b ω = suma S.casos (fun t => si ((Y t, Z t) = (Y ω, Z ω)) (S.w t)) := rfl
        have : S.w ω * q ω = (S.w ω * ((d ω)⁻¹ * (e ω)⁻¹) * b ω) * a ω := by
          show S.w ω * (a ω * b ω * ((d ω)⁻¹ * (e ω)⁻¹)) = _; grind
        rw [this, ea, ← suma_mul]
        apply suma_congr; intro s _
        have : S.w ω * ((d ω)⁻¹ * (e ω)⁻¹) * b ω * si ((X s, Z s) = (X ω, Z ω)) (S.w s)
            = (S.w ω * ((d ω)⁻¹ * (e ω)⁻¹) * si ((X s, Z s) = (X ω, Z ω)) (S.w s)) * b ω := by grind
        rw [this, eb, ← suma_mul]
        apply suma_congr; intro t _
        by_cases h1 : (X s, Z s) = (X ω, Z ω) <;> by_cases h2 : (Y t, Z t) = (Y ω, Z ω)
        · rw [si_pos h1, si_pos h2, si_pos ⟨h1, h2⟩]; grind
        · have h3 : ¬ ((X s, Z s) = (X ω, Z ω) ∧ (Y t, Z t) = (Y ω, Z ω)) := fun h => h2 h.2
          rw [si_neg h2, si_neg h3]; grind
        · have h3 : ¬ ((X s, Z s) = (X ω, Z ω) ∧ (Y t, Z t) = (Y ω, Z ω)) := fun h => h1 h.1
          rw [si_neg h1, si_neg h3]; grind
        · have h3 : ¬ ((X s, Z s) = (X ω, Z ω) ∧ (Y t, Z t) = (Y ω, Z ω)) := fun h => h1 h.1
          rw [si_neg h1, si_neg h3]; grind
      rw [suma_congr (fun ω _ => e2 ω), suma_comm]
      apply suma_congr; intro s _
      rw [suma_comm]
      apply suma_congr; intro t _
      rw [suma_mul]
    rw [e1]
    -- cota de la suma interior
    have hin : ∀ s ∈ S.casos, ∀ t ∈ S.casos,
        S.w s * S.w t * suma S.casos (fun ω => si ((X s, Z s) = (X ω, Z ω) ∧ (Y t, Z t) = (Y ω, Z ω)) (S.w ω * ((d ω)⁻¹ * (e ω)⁻¹)))
        ≤ S.w s * S.w t * si (Z t = Z s) ((e s)⁻¹) := by
      intro s hs t ht
      apply OrderedRing.mul_le_mul_of_nonneg_left _ (OrderedRing.mul_nonneg (S.nonneg s hs) (S.nonneg t ht))
      have hes : 0 ≤ (e s)⁻¹ := inv_nonneg' (S.p_nonneg Z s)
      by_cases hz : Z t = Z s
      · rw [si_pos hz]
        apply S.suma_grupo (fun ω => (X ω, Y ω, Z ω)) _ _ hes
        intro ω0 _ h0
        have hx0 : X s = X ω0 := congrArg Prod.fst h0.1
        have hz0 : Z s = Z ω0 := congrArg Prod.snd h0.1
        have hy0 : Y t = Y ω0 := congrArg Prod.fst h0.2
        constructor
        · intro ω
          constructor
          · intro h
            have h1 : X s = X ω := congrArg Prod.fst h.1
            have h2 : Z s = Z ω := congrArg Prod.snd h.1
            have h3 : Y t = Y ω := congrArg Prod.fst h.2
            simp only [Prod.mk.injEq]; exact ⟨h1 ▸ hx0, h3 ▸ hy0, h2 ▸ hz0⟩
          · intro h
            simp only [Prod.mk.injEq] at h ⊢
            exact ⟨⟨hx0.trans h.1.symm, hz0.trans h.2.2.symm⟩, hy0.trans h.2.1.symm, hz.trans (hz0.trans h.2.2.symm)⟩
        · intro ω h
          have h2 : Z s = Z ω := congrArg Prod.snd h.1
          have : e ω = e s := S.p_val Z h2.symm
          show (d ω)⁻¹ * (e ω)⁻¹ = (d ω)⁻¹ * (e s)⁻¹
          rw [this]
      · rw [si_neg hz]
        have : suma S.casos (fun ω => si ((X s, Z s) = (X ω, Z ω) ∧ (Y t, Z t) = (Y ω, Z ω)) (S.w ω * ((d ω)⁻¹ * (e ω)⁻¹))) = 0 := by
          rw [← suma_cero (α := α) S.casos]; apply suma_congr; intro ω _
          apply si_neg; intro h
          have h2 : Z s = Z ω := congrArg Prod.snd h.1
          have h4 : Z t = Z ω := congrArg Prod.snd h.2
          exact hz (h4.trans h2.symm)
        rw [this]; grind
    have h2 := suma_le (l := S.casos) (fun s hs => suma_le (l := S.casos) (fun t ht => hin s hs t ht))
    have h3 : suma S.casos (fun s => suma S.casos (fun t => S.w s * S.w t * si (Z t = Z s) ((e s)⁻¹))) ≤ suma S.casos S.w := by
      apply suma_le; intro s hs
      have : suma S.casos (fun t => S.w s * S.w t * si (Z t = Z s) ((e s)⁻¹)) = (S.w s * (e s)⁻¹) * e s := by
        have ee : e s = suma S.casos (fun t => si (Z t = Z s) (S.w t)) := rfl
        rw [show (S.w s * (e s)⁻¹) * e s = (S.w s * (e s)⁻¹) * suma S.casos (fun t => si (Z t = Z s) (S.w t)) from by rw [← ee], ← suma_mul]
        apply suma_congr; intro t _
        by_cases h : Z t = Z s
        · rw [si_pos h, si_pos h]; grind
        · rw [si_neg h, si_neg h]; grind
      rw [this]
      have hn := S.nonneg s hs
      by_cases h0 : e s = 0
      · rw [h0]; grind
      · grind
    rw [S.total] at h3
    exact Std.le_trans h2 h3
  have hq0 : ∀ ω ∈ S.casos, 0 < S.w ω → 0 < q ω := fun ω h1 h2 =>
    OrderedRing.mul_pos (OrderedRing.mul_pos (pa ω h1 h2) (pb ω h1 h2)) (OrderedRing.mul_pos (inv_pos' (pd ω h1 h2)) (inv_pos' (pe ω h1 h2)))
  have h := S.media_lg_le hl hq0 hq1
  have hs : suma S.casos (fun ω => S.w ω * lg (q ω))
      = suma S.casos (fun ω => S.w ω * lg (a ω)) + suma S.casos (fun ω => S.w ω * lg (b ω))
        - suma S.casos (fun ω => S.w ω * lg (d ω)) - suma S.casos (fun ω => S.w ω * lg (e ω)) := by
    rw [← suma_add, ← suma_sub, ← suma_sub]
    apply suma_congr; intro ω hω
    have hn := S.nonneg ω hω
    by_cases hw : S.w ω = 0
    · rw [hw]; grind
    · have hw' : 0 < S.w ω := by grind
      have h1 := pa ω hω hw'; have h2 := pb ω hω hw'; have h3 := pd ω hω hw'; have h4 := pe ω hω hw'
      have l1 := hl.mul h1 h2
      have l2 := hl.mul (hq0 ω hω hw') (OrderedRing.mul_pos h3 h4)
      have l3 := hl.mul h3 h4
      have eq : q ω * (d ω * e ω) = a ω * b ω := by
        show a ω * b ω * ((d ω)⁻¹ * (e ω)⁻¹) * (d ω * e ω) = _
        have : d ω ≠ 0 := by grind
        have : e ω ≠ 0 := by grind
        grind
      rw [eq, l1, l3] at l2
      have : lg (q ω) = lg (a ω) + lg (b ω) - lg (d ω) - lg (e ω) := by grind
      rw [this]; grind
  rw [hs] at h
  unfold H; grind

/-- Una variable que toma como máximo V valores tiene entropía lg V como máximo. -/
theorem H_le_card (hl : EsLog lg c) (X : W → A) (vals : List A) (hv : ∀ ω ∈ S.casos, X ω ∈ vals) :
    S.H lg X ≤ lg (vals.length : α) := by
  have hVpos : 0 < vals.length := by
    cases hc : S.casos with
    | nil => have := S.total; rw [hc] at this; simp only [suma_nil] at this; exfalso; grind
    | cons ω l => exact List.length_pos_of_mem (hv ω (by rw [hc]; simp))
  have hV : (0 : α) < (vals.length : α) := OrderedRing.pos_natCast_of_pos _ hVpos
  have hVn : (vals.length : α) ≠ 0 := by grind
  let q : W → α := fun ω => (S.p X ω)⁻¹ * (vals.length : α)⁻¹
  have hq0 : ∀ ω ∈ S.casos, 0 < S.w ω → 0 < q ω := fun ω h1 h2 =>
    OrderedRing.mul_pos (inv_pos' (S.p_pos X h1 h2)) (inv_pos' hV)
  have hq1 : suma S.casos (fun ω => S.w ω * q ω) ≤ 1 := by
    have h1 : suma S.casos (fun ω => S.w ω * q ω) ≤ suma S.casos (fun ω => suma vals (fun v => si (X ω = v) (S.w ω * q ω))) := by
      apply suma_le; intro ω hω
      have hn : 0 ≤ S.w ω * q ω := OrderedRing.mul_nonneg (S.nonneg ω hω)
        (OrderedRing.mul_nonneg (inv_nonneg' (S.p_nonneg X ω)) (inv_nonneg' (show 0 ≤ (vals.length : α) by grind)))
      have := le_suma_de_mem (l := vals) (f := fun v => si (X ω = v) (S.w ω * q ω)) (fun v _ => si_nonneg hn) (hv ω hω)
      simp only [si_pos] at this; exact this
    rw [suma_comm] at h1
    have h2 : suma vals (fun v => suma S.casos (fun ω => si (X ω = v) (S.w ω * q ω))) ≤ suma vals (fun _ => (vals.length : α)⁻¹) := by
      apply suma_le; intro v _
      apply S.suma_grupo X _ _ (inv_nonneg' (show 0 ≤ (vals.length : α) by grind))
      intro ω0 _ h0
      exact ⟨fun ω => by rw [h0], fun ω _ => rfl⟩
    rw [suma_const] at h2
    have : (vals.length : α) * (vals.length : α)⁻¹ = 1 := by grind
    rw [this] at h2
    exact Std.le_trans h1 h2
  have h := S.media_lg_le hl hq0 hq1
  have hs : suma S.casos (fun ω => S.w ω * lg (q ω))
      = 0 - suma S.casos (fun ω => S.w ω * lg (S.p X ω)) - lg (vals.length : α) := by
    have : lg (vals.length : α) = suma S.casos (fun ω => lg (vals.length : α) * S.w ω) := by rw [suma_mul, S.total]; grind
    rw [show (0 : α) - suma S.casos (fun ω => S.w ω * lg (S.p X ω)) = suma S.casos (fun ω => 0 - S.w ω * lg (S.p X ω)) from by rw [suma_sub, suma_cero]]
    rw [this, ← suma_sub]
    apply suma_congr; intro ω hω
    have hn := S.nonneg ω hω
    by_cases hw : S.w ω = 0
    · rw [hw]; grind
    · have hw' : 0 < S.w ω := by grind
      have h1 := S.p_pos X hω hw'
      have l2 := hl.mul (hq0 ω hω hw') (OrderedRing.mul_pos h1 hV)
      have l3 := hl.mul h1 hV
      have eq : q ω * (S.p X ω * (vals.length : α)) = 1 := by
        show (S.p X ω)⁻¹ * (vals.length : α)⁻¹ * (S.p X ω * (vals.length : α)) = 1
        have : S.p X ω ≠ 0 := by grind
        grind
      rw [eq, lg_uno hl, l3] at l2
      have : lg (q ω) = 0 - lg (S.p X ω) - lg (vals.length : α) := by grind
      rw [this]; grind
  rw [hs] at h
  unfold H; grind

/-- Una constante no tiene entropía. -/
theorem H_const (hl : EsLog lg c) (x : A) : S.H lg (fun _ => x) = 0 := by
  have : ∀ ω, S.p (fun _ : W => x) ω = 1 := by
    intro ω
    show suma S.casos (fun a => si (x = x) (S.w a)) = 1
    rw [← S.total]; apply suma_congr; intro a _; exact si_pos rfl _
  unfold H
  rw [suma_congr (fun ω _ => by rw [this ω, lg_uno hl])]
  have : suma S.casos (fun ω => S.w ω * (0 : α)) = 0 :=
    (suma_congr (fun a _ => by grind)).trans (suma_cero (α := α) S.casos)
  rw [this]; grind

/-- Subaditividad: H(X,Y) ≤ H(X) + H(Y). -/
theorem H_subad (hl : EsLog lg c) (X : W → A) (Y : W → B) : S.H lg (fun ω => (X ω, Y ω)) ≤ S.H lg X + S.H lg Y := by
  have h := S.H_submod hl X Y (fun _ => ())
  rw [S.H_const hl] at h
  rw [S.H_congr (Y := fun ω => (X ω, Y ω)) (by intro a b; simp)] at h
  rw [S.H_congr (X := fun ω => (X ω, ())) (Y := X) (by intro a b; simp)] at h
  rw [S.H_congr (X := fun ω => (Y ω, ())) (Y := Y) (by intro a b; simp)] at h
  grind

/-- Independencia: la probabilidad conjunta de dos sucesos cualesquiera es el producto. -/
def Indep (X : W → A) (Y : W → B) : Prop :=
  ∀ (Q : A → Prop) (R : B → Prop), S.P (fun ω => Q (X ω) ∧ R (Y ω)) = S.P (fun ω => Q (X ω)) * S.P (fun ω => R (Y ω))

theorem Indep.comp {S : Espacio α W} {X : W → A} {Y : W → B} (h : S.Indep X Y) (g : A → C) : S.Indep (fun ω => g (X ω)) Y :=
  fun Q R => h (fun a => Q (g a)) R

/-- Si son independientes, las entropías se suman. -/
theorem H_indep (hl : EsLog lg c) {X : W → A} {Y : W → B} (h : S.Indep X Y) :
    S.H lg (fun ω => (X ω, Y ω)) = S.H lg X + S.H lg Y := by
  have hp : ∀ ω, S.p (fun ω => (X ω, Y ω)) ω = S.p X ω * S.p Y ω := by
    intro ω
    have := h (fun x => x = X ω) (fun y => y = Y ω)
    unfold p; rw [← this]
    apply suma_congr; intro a _; exact si_congr (by simp) _
  unfold H
  have : suma S.casos (fun ω => S.w ω * lg (S.p (fun ω => (X ω, Y ω)) ω))
      = suma S.casos (fun ω => S.w ω * lg (S.p X ω)) + suma S.casos (fun ω => S.w ω * lg (S.p Y ω)) := by
    rw [← suma_add]; apply suma_congr; intro ω hω
    have hn := S.nonneg ω hω
    by_cases hw : S.w ω = 0
    · rw [hw]; grind
    · rw [hp, hl.mul (S.p_pos X hω (by grind)) (S.p_pos Y hω (by grind))]; grind
  rw [this]; grind

/-- Si los productos de probabilidades coinciden, coinciden las sumas de entropías. -/
theorem H_prod (hl : EsLog lg c) {X : W → A} {Y : W → B} {Z : W → C} {U : W → T}
    (h : ∀ ω ∈ S.casos, S.p X ω * S.p Y ω = S.p Z ω * S.p U ω) :
    S.H lg X + S.H lg Y = S.H lg Z + S.H lg U := by
  have : suma S.casos (fun ω => S.w ω * lg (S.p X ω)) + suma S.casos (fun ω => S.w ω * lg (S.p Y ω))
      = suma S.casos (fun ω => S.w ω * lg (S.p Z ω)) + suma S.casos (fun ω => S.w ω * lg (S.p U ω)) := by
    rw [← suma_add, ← suma_add]; apply suma_congr; intro ω hω
    have hn := S.nonneg ω hω
    by_cases hw : S.w ω = 0
    · rw [hw]; grind
    · have hw' : 0 < S.w ω := by grind
      have l1 := hl.mul (S.p_pos X hω hw') (S.p_pos Y hω hw')
      have l2 := hl.mul (S.p_pos Z hω hw') (S.p_pos U hω hw')
      rw [h ω hω, l2] at l1
      grind
  unfold H; grind
end Espacio
end
end Ignorancia

/-
  Teorema 2, punto 4, con logaritmos (profundidad y complejidad máximas), y corolario 1.
-/

namespace Ignorancia
section
variable {α : Type} [Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [OrderedRing α]
variable {lg : α → α} {c : α}

theorem lg_pos (hl : EsLog lg c) {x : α} (hx : 1 < x) : 0 < lg x := by
  have hx0 : 0 < x := by grind
  have h := hl.tan (inv_pos' hx0)
  have m := hl.mul hx0 (inv_pos' hx0)
  have hxn : x ≠ 0 := by grind
  have e : x * x⁻¹ = 1 := by grind
  rw [e, lg_uno hl] at m
  have p := OrderedRing.mul_pos hl.pos (OrderedRing.mul_pos (show 0 < x - 1 by grind) (inv_pos' hx0))
  have e2 : c * ((x - 1) * x⁻¹) = - (c * (x⁻¹ - 1)) := by grind
  rw [e2] at p; grind

theorem pow_pos' {x : α} (h : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; grind
  | succ n ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_pos ih h

theorem lg_pow (hl : EsLog lg c) {x : α} (hx : 0 < x) (n : Nat) : lg (x ^ n) = (n : α) * lg x := by
  induction n with
  | zero => rw [Semiring.pow_zero, lg_uno hl, Semiring.natCast_zero]; grind
  | succ n ih => rw [Semiring.pow_succ, hl.mul (pow_pos' hx n) hx, ih, Semiring.natCast_succ]; grind

/-- Teorema 2, punto 4. Con λβ > 1 y presupuesto k: (n + 1) ≤ lg(1 + (λβ − 1)·k/i)/lg(λβ), y el número M de saberes del producto,
    β^(n+1) = 1 + (β − 1)·M, cumple lg(1 + (β − 1)·M) ≤ γ·lg(1 + (λβ − 1)·k/i), con γ = lg β/lg(λβ) ≥ 1. -/
theorem teorema2_profundidad (hl : EsLog lg c) {lam i k : α} (β n : Nat) (hi : 0 < i) (hlam : lam ≤ 1)
    (hx : 1 < lam * (β : α)) (hcabe : i * med (cierre lam β n) ≤ k) :
    let γ : α := lg (β : α) / lg (lam * (β : α))
    let M : α := suma (List.range (n + 1)) (fun l => (β : α) ^ l)
    ((n : α) + 1) ≤ lg (1 + (lam * (β : α) - 1) * (k / i)) / lg (lam * (β : α))
    ∧ lg (1 + ((β : α) - 1) * M) ≤ γ * lg (1 + (lam * (β : α) - 1) * (k / i)) ∧ 1 ≤ γ := by
  intro γ M
  have h := (teorema2_supercritico β n hi hx).mp hcabe
  have hx0 : 0 < lam * (β : α) := by grind
  have hlx := lg_pos hl hx
  have hlxn : lg (lam * (β : α)) ≠ 0 := by grind
  have hβ : lam * (β : α) ≤ (β : α) := by
    have := OrderedRing.mul_le_mul_of_nonneg_right hlam (show (0 : α) ≤ (β : α) from OrderedRing.natCast_nonneg); grind
  have hβ0 : 0 < (β : α) := by grind
  have h1 := lg_mono hl (pow_pos' hx0 (n + 1)) h
  rw [lg_pow hl hx0, Semiring.natCast_succ] at h1
  have hMe : 1 + ((β : α) - 1) * M = (β : α) ^ (n + 1) := by
    have := geometrica_cerrada (β : α) n
    show 1 + ((β : α) - 1) * suma (List.range (n + 1)) (fun l => (β : α) ^ l) = _
    grind
  have hγ : 1 ≤ γ := by
    apply le_div_de hlx; have := lg_mono hl hx0 hβ; grind
  refine ⟨le_div_de hlx h1, ?_, hγ⟩
  rw [hMe, lg_pow hl hβ0, Semiring.natCast_succ]
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left h1 (show 0 ≤ γ by grind)
  have e : γ * (((n : α) + 1) * lg (lam * (β : α))) = ((n : α) + 1) * lg (β : α) := by
    show lg (β : α) / lg (lam * (β : α)) * _ = _; grind
  rw [e] at h2; exact h2

/-- Corolario 1. Si λβ < 1 − i·u/k, con u interfaces por persona, queda capacidad para poseer algo: i·u/(1 − λβ) < k. -/
theorem corolario1 {x i u k : α} (hi : 0 ≤ i) (hu : 0 ≤ u) (hk : 0 < k) (hx : x < 1 - i * u / k) : i / (1 - x) * u < k := by
  have hkn : k ≠ 0 := by grind
  have h0 : 0 ≤ i * u / k := le_div_de hk (by have := OrderedRing.mul_nonneg hi hu; grind)
  have hd : 0 < 1 - x := by grind
  have hdn : 1 - x ≠ 0 := by grind
  have h1 := (Field.IsOrdered.mul_lt_mul_iff_of_pos_right hk).mpr (show i * u / k < 1 - x by grind)
  have e1 : i * u / k * k = i * u := by grind
  rw [e1] at h1
  have h2 := (Field.IsOrdered.mul_lt_mul_iff_of_pos_right (inv_pos' hd)).mpr h1
  have e2 : (1 - x) * k * (1 - x)⁻¹ = k := by grind
  have e3 : i * u * (1 - x)⁻¹ = i / (1 - x) * u := by grind
  rw [e2, e3] at h2; exact h2
end
end Ignorancia

/-
  Proposición 2 (relevo y progreso), proposición 5 (máquina derivada, estado estacionario) y proposición 6 (retén óptimo y canon).
-/

namespace Ignorancia
section
variable {α : Type} [Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [OrderedRing α]

/-- Con x entre 0 y 1, las potencias de x bajan de cualquier cota (en un cuerpo arquimediano, como los reales). -/
theorem potencia_pequena (hArq : ∀ y : α, ∃ n : Nat, y < (n : α)) {x ε : α} (hx0 : 0 ≤ x) (hx1 : x < 1) (hε : 0 < ε) :
    ∃ n : Nat, ∀ m, n ≤ m → x ^ m < ε := by
  have hnn : ∀ m : Nat, 0 ≤ x ^ m := by
    intro m; induction m with
    | zero => rw [Semiring.pow_zero]; grind
    | succ m ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih hx0
  -- x^m·(1 + m·(1 − x)) ≤ 1
  have hB : ∀ m : Nat, x ^ m * (1 + (m : α) * (1 - x)) ≤ 1 := by
    intro m; induction m with
    | zero => rw [Semiring.pow_zero, Semiring.natCast_zero]; grind
    | succ m ih =>
      rw [Semiring.pow_succ, Semiring.natCast_succ]
      have hm0 : (0 : α) ≤ (m : α) := OrderedRing.natCast_nonneg
      have h1 : 0 ≤ (1 - x) * (1 - x) := OrderedRing.mul_nonneg (by grind) (by grind)
      have h2 := OrderedRing.mul_nonneg (hnn m) (OrderedRing.mul_nonneg (show 0 ≤ (m : α) + 1 by grind) h1)
      generalize x ^ m = y at *
      generalize (m : α) = q at *
      grind
  obtain ⟨n, hn⟩ := hArq ((1 / ε) / (1 - x))
  refine ⟨n, ?_⟩
  intro m hm
  have hd : 0 < 1 - x := by grind
  have hdn : 1 - x ≠ 0 := by grind
  have hεn : ε ≠ 0 := by grind
  have hnm : (n : α) ≤ (m : α) := OrderedRing.natCast_le_natCast_of_le (R := α) _ _ hm
  have h1 := (Field.IsOrdered.mul_lt_mul_iff_of_pos_right hd).mpr (show (1 / ε) / (1 - x) < (m : α) by grind)
  have e1 : (1 / ε) / (1 - x) * (1 - x) = 1 / ε := by grind
  rw [e1] at h1
  have h2 := (Field.IsOrdered.mul_lt_mul_iff_of_pos_left hε).mpr (show 1 / ε < 1 + (m : α) * (1 - x) by grind)
  have e2 : ε * (1 / ε) = 1 := by grind
  rw [e2] at h2
  have hpos : 0 < 1 + (m : α) * (1 - x) := by
    have := OrderedRing.mul_nonneg (show (0 : α) ≤ (m : α) from OrderedRing.natCast_nonneg) (show 0 ≤ 1 - x by grind); grind
  have h3 := hB m
  exact (Field.IsOrdered.mul_lt_mul_iff_of_pos_right hpos).mp (by grind)

/-- Teorema 2, punto 2 (límite): con λβ < 1 el coste medio se acerca a i/(1 − λβ) tanto como se quiera al crecer n. -/
theorem teorema2_limite (hArq : ∀ y : α, ∃ n : Nat, y < (n : α)) {lam i ε : α} (β : Nat) (hl : 0 ≤ lam) (hi : 0 ≤ i)
    (hx : lam * (β : α) < 1) (hε : 0 < ε) : ∃ n0 : Nat, ∀ n, n0 ≤ n → i / (1 - lam * (β : α)) - i * med (cierre lam β n) < ε := by
  have hx0 : 0 ≤ lam * (β : α) := OrderedRing.mul_nonneg hl OrderedRing.natCast_nonneg
  have hd : 0 < 1 - lam * (β : α) := by grind
  have hdn : 1 - lam * (β : α) ≠ 0 := by grind
  let e : α := ε * (1 - lam * (β : α)) / (i + 1)
  have hi1 : 0 < i + 1 := by grind
  have hin : i + 1 ≠ 0 := by grind
  have he : 0 < e := by
    have := OrderedRing.mul_pos (OrderedRing.mul_pos hε hd) (inv_pos' hi1)
    show 0 < ε * (1 - lam * (β : α)) / (i + 1); grind
  obtain ⟨n0, hn0⟩ := potencia_pequena hArq hx0 hx he
  refine ⟨n0, ?_⟩
  intro n hn
  rw [(teorema2_subcritico β n hl hi hx).2]
  have h1 := hn0 (n + 1) (by omega)
  have hp := pow_nonneg' hx0 (n + 1)
  generalize (lam * (β : α)) ^ (n + 1) = y at *
  have h2 := (Field.IsOrdered.mul_lt_mul_iff_of_pos_left hi1).mpr h1
  have e1 : (i + 1) * e = ε * (1 - lam * (β : α)) := by show (i + 1) * (ε * (1 - lam * (β : α)) / (i + 1)) = _; grind
  rw [e1] at h2
  have h3 : i * y < ε * (1 - lam * (β : α)) := by grind
  have h4 := (Field.IsOrdered.mul_lt_mul_iff_of_pos_right (inv_pos' hd)).mpr h3
  have e2 : ε * (1 - lam * (β : α)) * (1 - lam * (β : α))⁻¹ = ε := by grind
  rw [e2] at h4; grind

/-- Una sucesión no negativa que en cada paso se contrae por x < 1, salvo un error que tiende a 0, tiende a 0. -/
theorem contraccion (hArq : ∀ y : α, ∃ n : Nat, y < (n : α)) {x : α} (hx0 : 0 ≤ x) (hx1 : x < 1) (e δ : Nat → α)
    (hrec : ∀ n, e (n + 1) ≤ x * e n + δ n) (he : ∀ n, 0 ≤ e n) (hδ : ∀ ε : α, 0 < ε → ∃ n0, ∀ n, n0 ≤ n → δ n < ε)
    {ε : α} (hε : 0 < ε) : ∃ n0, ∀ n, n0 ≤ n → e n < ε := by
  have h2n : (2 : α) ≠ 0 := by grind
  have h2p : (0 : α) < 2 := by grind
  let h : α := ε / 2
  have hh2 : h * 2 = ε := by show ε / 2 * 2 = ε; grind
  have hh : 0 < h := by grind
  obtain ⟨n0, hn0⟩ := hδ (h * (1 - x)) (OrderedRing.mul_pos hh (by grind))
  have key : ∀ m, e (n0 + m) ≤ x ^ m * e n0 + h := by
    intro m; induction m with
    | zero => rw [Semiring.pow_zero, Nat.add_zero]; grind
    | succ m ih =>
      have a1 := hrec (n0 + m)
      have a2 := hn0 (n0 + m) (by omega)
      have a3 := OrderedRing.mul_le_mul_of_nonneg_left ih hx0
      rw [Semiring.pow_succ]
      have : n0 + (m + 1) = n0 + m + 1 := by omega
      rw [this]
      generalize x ^ m = y at *
      generalize e n0 = e0 at *
      grind
  have hE : 0 < e n0 + 1 := by have := he n0; grind
  have hEn : e n0 + 1 ≠ 0 := by grind
  have hq : 0 < h / (e n0 + 1) := by have := OrderedRing.mul_pos hh (inv_pos' hE); grind
  obtain ⟨m0, hm0⟩ := potencia_pequena hArq hx0 hx1 hq
  refine ⟨n0 + m0, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = n0 + m := ⟨n - n0, by omega⟩
  have b1 := key m
  have b2 := (Field.IsOrdered.mul_lt_mul_iff_of_pos_right hE).mpr (hm0 m (by omega))
  have b3 : h / (e n0 + 1) * (e n0 + 1) = h := by grind
  rw [b3] at b2
  have b4 : 0 ≤ x ^ m := pow_nonneg' hx0 m
  generalize x ^ m = y at *
  generalize e n0 = e0 at *
  grind

/-- Teorema 2, punto 5 (varianza): con λβ < 1, la varianza del cierre se acerca a λβ·(1 − λ)/(1 − λβ)³ tanto como se quiera. -/
theorem teorema2_varianza_limite (hArq : ∀ y : α, ∃ n : Nat, y < (n : α)) {lam ε : α} (β : Nat) (hl : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hx : lam * (β : α) < 1) (hε : 0 < ε) : ∃ n0 : Nat, ∀ n, n0 ≤ n →
      (lam * (β : α)) * (1 - lam) / ((1 - lam * (β : α)) * (1 - lam * (β : α)) * (1 - lam * (β : α))) - var (cierre lam β n) < ε := by
  have hx0 : 0 ≤ lam * (β : α) := OrderedRing.mul_nonneg hl OrderedRing.natCast_nonneg
  have hd : 0 < 1 - lam * (β : α) := by grind
  have hdn : 1 - lam * (β : α) ≠ 0 := by grind
  let M : α := (1 - lam * (β : α))⁻¹
  have hM : 0 < M := inv_pos' hd
  have hMd : M * (1 - lam * (β : α)) = 1 := by show (1 - lam * (β : α))⁻¹ * _ = 1; grind
  have hV : (lam * (β : α)) * (1 - lam) / ((1 - lam * (β : α)) * (1 - lam * (β : α)) * (1 - lam * (β : α)))
      = (lam * (β : α)) * (1 - lam) * (M * M * M) := by
    show _ = (lam * (β : α)) * (1 - lam) * ((1 - lam * (β : α))⁻¹ * (1 - lam * (β : α))⁻¹ * (1 - lam * (β : α))⁻¹)
    generalize 1 - lam * (β : α) = q at *; grind
  have hcota : ∀ n, var (cierre lam β n) ≤ (lam * (β : α)) * (1 - lam) * (M * M * M) := by
    intro n; rw [← hV]; exact teorema2_varianza β n hl hl1 hx
  have hm : ∀ n, 0 ≤ med (cierre lam β n) ∧ med (cierre lam β n) ≤ M := by
    intro n
    constructor
    · rw [teorema2_media]; exact suma_nonneg (fun l _ => pow_nonneg' hx0 l)
    · have := (teorema2_subcritico (i := (1 : α)) β n hl (by grind) hx).1
      have e : (1 : α) / (1 - lam * (β : α)) = M := by show _ = (1 - lam * (β : α))⁻¹; grind
      rw [e] at this; grind
  rw [hV]
  have hc : 0 ≤ (lam * (β : α)) * (1 - lam) := OrderedRing.mul_nonneg hx0 (by grind)
  apply contraccion hArq hx0 hx (fun n => (lam * (β : α)) * (1 - lam) * (M * M * M) - var (cierre lam β n))
    (fun n => (lam * (β : α)) * (1 - lam) * (M * M - med (cierre lam β n) * med (cierre lam β n))) ?_ ?_ ?_ hε
  · intro n
    rw [cierre_var_rec]
    have e : (lam * (β : α)) * (1 - lam) * (M * M * M) = (lam * (β : α)) * ((lam * (β : α)) * (1 - lam) * (M * M * M)) + (lam * (β : α)) * (1 - lam) * (M * M) := by
      have : (lam * (β : α)) * (1 - lam) * (M * M) = (lam * (β : α)) * (1 - lam) * (M * M) * (M * (1 - lam * (β : α))) := by rw [hMd]; grind
      rw [this]; grind
    generalize lam * (β : α) = x at *
    grind
  · intro n; have := hcota n; grind
  · intro η hη
    -- M² − m² ≤ 2M·(M − m), y M − m tiende a 0
    let C : α := (lam * (β : α)) * (1 - lam) * (2 * M) + 1
    have hC0 : 0 ≤ (lam * (β : α)) * (1 - lam) * (2 * M) := OrderedRing.mul_nonneg hc (by grind)
    have hC : 0 < C := by show 0 < _ + 1; grind
    have hCn : C ≠ 0 := by grind
    have hηC : 0 < η / C := by have := OrderedRing.mul_pos hη (inv_pos' hC); grind
    obtain ⟨n0, hn0⟩ := teorema2_limite hArq (i := (1 : α)) β hl (by grind) hx hηC
    refine ⟨n0, ?_⟩
    intro n hn
    have h1 := hn0 n hn
    have e : (1 : α) / (1 - lam * (β : α)) = M := by show _ = (1 - lam * (β : α))⁻¹; grind
    rw [e] at h1
    obtain ⟨m0, m1⟩ := hm n
    generalize med (cierre lam β n) = m at *
    have h2 : 0 ≤ (M - m) * (M - m) := OrderedRing.mul_nonneg (by grind) (by grind)
    have h3 : M * M - m * m ≤ 2 * M * (M - m) := by grind
    have h4 := OrderedRing.mul_le_mul_of_nonneg_left h3 hc
    have h5 := (Field.IsOrdered.mul_lt_mul_iff_of_pos_left hC).mpr (show M - m < η / C by grind)
    have h6 : C * (η / C) = η := by grind
    rw [h6] at h5
    have h7 : C * (M - m) = (lam * (β : α)) * (1 - lam) * (2 * M * (M - m)) + (M - m) := by
      show ((lam * (β : α)) * (1 - lam) * (2 * M) + 1) * (M - m) = _; grind
    rw [h7] at h5
    grind

/-- Teorema 2, punto 2: mientras, el producto contiene al menos n + 1 saberes si β ≥ 1, sin cota. -/
theorem producto_crece {β : Nat} (hβ : 1 ≤ β) (n : Nat) : (n : α) + 1 ≤ suma (List.range (n + 1)) (fun l => (β : α) ^ l) := by
  have h1 : (1 : α) ≤ (β : α) := by
    have := OrderedRing.natCast_le_natCast_of_le (R := α) _ _ hβ; rw [Semiring.natCast_one] at this; exact this
  have hp : ∀ l : Nat, (1 : α) ≤ (β : α) ^ l := by
    intro l; induction l with
    | zero => rw [Semiring.pow_zero]; grind
    | succ l ih =>
      rw [Semiring.pow_succ]
      have := OrderedRing.mul_nonneg (show 0 ≤ (β : α) ^ l - 1 by grind) (show 0 ≤ (β : α) - 1 by grind); grind
  have := suma_le (l := List.range (n + 1)) (f := fun _ => (1 : α)) (g := fun l => (β : α) ^ l) (fun l _ => hp l)
  rw [suma_const, List.length_range, Semiring.natCast_succ] at this; grind

/-- K en la generación t. -/
def generacion (A N k ι c ρ φ K0 : α) : Nat → α
  | 0 => K0
  | t + 1 => generacion A N k ι c ρ φ K0 t + A * (N * (k - ι * c) - ρ * (1 + ι * φ) * generacion A N k ι c ρ φ K0 t)

/-- Proposición 2. Forma cerrada: K_t = K* − (K* − K₀)·(1 − A·ρ·(1 + ι·φ))^t, con K* la capacidad del teorema 1. -/
theorem proposicion2_forma {A N k ι c ρ φ K0 : α} (hρ : ρ ≠ 0) (hφ : 1 + ι * φ ≠ 0) (t : Nat) :
    let Kmax : α := N / ρ * ((k - ι * c) / (1 + ι * φ))
    generacion A N k ι c ρ φ K0 t = Kmax - (Kmax - K0) * (1 - A * ρ * (1 + ι * φ)) ^ t := by
  intro Kmax
  have hK : ρ * (1 + ι * φ) * Kmax = N * (k - ι * c) := by
    show ρ * (1 + ι * φ) * (N / ρ * ((k - ι * c) / (1 + ι * φ))) = _
    generalize 1 + ι * φ = q at *; grind
  induction t with
  | zero => simp only [generacion, Semiring.pow_zero]; grind
  | succ t ih =>
    simp only [generacion]; rw [ih, ← hK, Semiring.pow_succ]
    generalize 1 + ι * φ = q at *
    generalize (1 - A * ρ * q) ^ t = y at *
    grind

/-- Proposición 2. Si 0 < A·ρ·(1 + ι·φ) < 1 y se parte por debajo de K*, el saber crece en cada generación y no la rebasa. -/
theorem proposicion2_monotona {A N k ι c ρ φ K0 : α} (hρ : ρ ≠ 0) (hφ : 1 + ι * φ ≠ 0)
    (h0 : 0 < A * ρ * (1 + ι * φ)) (h1 : A * ρ * (1 + ι * φ) < 1) (hK0 : K0 ≤ N / ρ * ((k - ι * c) / (1 + ι * φ))) (t : Nat) :
    generacion A N k ι c ρ φ K0 t ≤ generacion A N k ι c ρ φ K0 (t + 1)
    ∧ generacion A N k ι c ρ φ K0 (t + 1) ≤ N / ρ * ((k - ι * c) / (1 + ι * φ)) := by
  have a := proposicion2_forma (A := A) (N := N) (k := k) (c := c) (K0 := K0) hρ hφ t
  have b := proposicion2_forma (A := A) (N := N) (k := k) (c := c) (K0 := K0) hρ hφ (t + 1)
  simp only at a b
  rw [a, b, Semiring.pow_succ]
  generalize N / ρ * ((k - ι * c) / (1 + ι * φ)) = M at *
  generalize A * ρ * (1 + ι * φ) = q at *
  have hp : ∀ n : Nat, 0 ≤ (1 - q) ^ n := by
    intro n; induction n with
    | zero => rw [Semiring.pow_zero]; grind
    | succ n ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih (by grind)
  have h2 := OrderedRing.mul_nonneg (show 0 ≤ M - K0 by grind) (hp t)
  have h3 := OrderedRing.mul_nonneg h2 (show 0 ≤ q by grind)
  have h4 := OrderedRing.mul_nonneg h2 (show 0 ≤ 1 - q by grind)
  generalize (1 - q) ^ t = y at *
  constructor <;> grind

/-- Proposición 2, convergencia: el saber se acerca a K* tanto como se quiera. -/
theorem proposicion2_converge (hArq : ∀ y : α, ∃ n : Nat, y < (n : α)) {A N k ι c ρ φ K0 ε : α} (hρ : ρ ≠ 0) (hφ : 1 + ι * φ ≠ 0)
    (h0 : 0 < A * ρ * (1 + ι * φ)) (h1 : A * ρ * (1 + ι * φ) < 1) (hK0 : K0 ≤ N / ρ * ((k - ι * c) / (1 + ι * φ))) (hε : 0 < ε) :
    ∃ t0 : Nat, ∀ t, t0 ≤ t → N / ρ * ((k - ι * c) / (1 + ι * φ)) - generacion A N k ι c ρ φ K0 t < ε := by
  let D : α := N / ρ * ((k - ι * c) / (1 + ι * φ)) - K0
  have hD : 0 ≤ D := by show 0 ≤ N / ρ * ((k - ι * c) / (1 + ι * φ)) - K0; grind
  have hD1 : 0 < D + 1 := by grind
  have hDn : D + 1 ≠ 0 := by grind
  have he : 0 < ε / (D + 1) := by have := OrderedRing.mul_pos hε (inv_pos' hD1); grind
  obtain ⟨t0, ht0⟩ := potencia_pequena hArq (x := 1 - A * ρ * (1 + ι * φ)) (by grind) (by grind) he
  refine ⟨t0, ?_⟩
  intro t ht
  have f := proposicion2_forma (A := A) (N := N) (k := k) (c := c) (K0 := K0) hρ hφ t
  simp only at f
  rw [f]
  have h2 := ht0 t ht
  have hp : 0 ≤ (1 - A * ρ * (1 + ι * φ)) ^ t := pow_nonneg' (by grind) t
  have h3 := (Field.IsOrdered.mul_lt_mul_iff_of_pos_left hD1).mpr h2
  have e1 : (D + 1) * (ε / (D + 1)) = ε := by grind
  rw [e1] at h3
  have e2 : N / ρ * ((k - ι * c) / (1 + ι * φ)) - (N / ρ * ((k - ι * c) / (1 + ι * φ))
      - (N / ρ * ((k - ι * c) / (1 + ι * φ)) - K0) * (1 - A * ρ * (1 + ι * φ)) ^ t) = D * (1 - A * ρ * (1 + ι * φ)) ^ t := by
    show _ = (N / ρ * ((k - ι * c) / (1 + ι * φ)) - K0) * _; grind
  rw [e2]
  generalize (1 - A * ρ * (1 + ι * φ)) ^ t = y at *
  grind

/-- Proposición 5, punto 2. Con a/θ = w − g (indiferencia) y θ constante, r = (ω/κ)·a/(w − g − a), que es positivo si a < w − g. -/
theorem proposicion5_estacionario {κ ω a w g θ r : α} (hκ : 0 < κ) (hω : 0 < ω) (ha : 0 < a) (hwg : a < w - g)
    (hθ : θ = a / (w - g)) (hest : κ * r * (1 - θ) - ω * θ = 0) :
    r = ω / κ * (a / (w - g - a)) ∧ 0 < r ∧ 0 < θ ∧ θ < 1 := by
  have hd : 0 < w - g := by grind
  have hdn : w - g ≠ 0 := by grind
  have he : 0 < w - g - a := by grind
  have hen : w - g - a ≠ 0 := by grind
  have hκn : κ ≠ 0 := by grind
  have h1 : θ * (w - g) = a := by rw [hθ]; grind
  have hr : r = ω / κ * (a / (w - g - a)) := by
    have h2 : (κ * r * (1 - θ) - ω * θ) * (w - g) = 0 := by rw [hest]; grind
    have h3 : κ * r * (w - g - a) = ω * a := by grind
    grind
  have p1 : 0 < ω / κ * (a / (w - g - a)) := by
    have i1 := inv_pos' hκ; have i2 := inv_pos' he
    have := OrderedRing.mul_pos (OrderedRing.mul_pos hω i1) (OrderedRing.mul_pos ha i2)
    grind
  have pt : 0 < θ := by
    rw [hθ]; have := OrderedRing.mul_pos ha (inv_pos' hd); grind
  refine ⟨hr, by rw [hr]; exact p1, pt, ?_⟩
  -- θ < 1
  have h4 : (1 - θ) * (w - g) = w - g - a := by grind
  by_cases h : θ < 1
  · exact h
  · have := OrderedRing.mul_nonneg (show 0 ≤ θ - 1 by grind) (show 0 ≤ w - g by grind)
    grind

/-- Proposición 4, punto 1. Con coste de relevo w = Ca/(q·T), si a < w − g, lo que ingresa y valora un aprendiz en toda su vida
    laboral no paga el coste de aprender: no compensa entrar. -/
theorem proposicion4_entrada {a g q T Ca : α} (hq : 0 < q * T) (h : a < Ca / (q * T) - g) : (a + g) * (q * T) < Ca := by
  have hn : q * T ≠ 0 := by grind
  have h1 := (Field.IsOrdered.mul_lt_mul_iff_of_pos_right hq).mpr (show a + g < Ca / (q * T) by grind)
  have e : Ca / (q * T) * (q * T) = Ca := by grind
  rw [e] at h1; exact h1

/-- Proposición 4, punto 3 (histéresis). Si reaprender cuesta Cr > Ca, hay precios que pagarían aprender con maestro y no pagan
    volver a empezar sin él. -/
theorem proposicion4_histeresis {g q T Ca Cr : α} (hq : 0 < q * T) (hC : Ca < Cr) :
    ∃ a : α, Ca < (a + g) * (q * T) ∧ (a + g) * (q * T) < Cr := by
  have hn : q * T ≠ 0 := by grind
  have h2 : (2 : α) ≠ 0 := by grind
  refine ⟨(Ca + Cr) / 2 / (q * T) - g, ?_⟩
  have e : ((Ca + Cr) / 2 / (q * T) - g + g) * (q * T) = (Ca + Cr) / 2 := by grind
  rw [e]
  have e2 : (Ca + Cr) / 2 * 2 = Ca + Cr := by grind
  generalize (Ca + Cr) / 2 = x at *
  constructor <;> grind

/-- Proposición 5, punto 1. Sin práctica humana (r = 0), con ω > 0 y la máquina en uso (θ > 0), la competencia cae: no es un
    estado estacionario. -/
theorem proposicion5_sin_humanos {κ ω θ r : α} (hω : 0 < ω) (hθ : 0 < θ) (hr : r = 0) : κ * r * (1 - θ) - ω * θ < 0 := by
  subst hr; have := OrderedRing.mul_pos hω hθ; grind

/-- Proposición 5, punto 3. Con renovación autónoma κ₀, r = 0 es estacionario en θ = κ₀/(κ₀ + ω); si ese nivel no baja de
    a/(w − g), el servicio no cuesta más que w − g y nadie entra. -/
theorem proposicion5_autonoma {κ0 ω a w g θ : α} (hκ : 0 < κ0) (hω : 0 < ω) (hwg : 0 < w - g)
    (hθ : θ = κ0 / (κ0 + ω)) (hniv : a / (w - g) ≤ θ) : κ0 * (1 - θ) - ω * θ = 0 ∧ a / θ ≤ w - g := by
  have hs : κ0 + ω ≠ 0 := by grind
  have h1 : θ * (κ0 + ω) = κ0 := by rw [hθ]; grind
  have pt : 0 < θ := by
    rw [hθ]; have := OrderedRing.mul_pos hκ (inv_pos' (show 0 < κ0 + ω by grind)); grind
  constructor
  · grind
  · apply div_le_de pt
    have h2 := OrderedRing.mul_le_mul_of_nonneg_right hniv (show 0 ≤ w - g by grind)
    have hn : w - g ≠ 0 := by grind
    have e : a / (w - g) * (w - g) = a := by grind
    rw [e] at h2; grind

variable {lg : α → α}

/-- Coste J(r) = b·r + M·lg(r₁/r), con M = ν·L·τ/ln(1 + μ) y lg el logaritmo natural (c = 1). -/
def coste6 (lg : α → α) (b M r1 r : α) : α := b * r + M * lg (r1 * r⁻¹)

theorem lg_cociente (hl : EsLog lg 1) {x y : α} (hx : 0 < x) (hy : 0 < y) : lg (x * y⁻¹) = lg x - lg y := by
  have h := hl.mul (OrderedRing.mul_pos hx (inv_pos' hy)) hy
  have : y ≠ 0 := by grind
  have e : x * y⁻¹ * y = x := by grind
  rw [e] at h; grind

/-- Proposición 6. El coste tiene su mínimo en r̂ = M/b = ν·L·τ/(b·ln(1 + μ)). -/
theorem proposicion6 (hl : EsLog lg 1) {b M r1 r : α} (hb : 0 < b) (hM : 0 < M) (hr1 : 0 < r1) (hr : 0 < r) :
    coste6 lg b M r1 (M / b) ≤ coste6 lg b M r1 r := by
  have hbn : b ≠ 0 := by grind
  have hMn : M ≠ 0 := by grind
  have h0 : 0 < M / b := by have := OrderedRing.mul_pos hM (inv_pos' hb); grind
  have h0n : M / b ≠ 0 := by grind
  unfold coste6
  rw [lg_cociente hl hr1 h0, lg_cociente hl hr1 hr]
  have t := hl.tan (OrderedRing.mul_pos hr (inv_pos' h0))
  rw [lg_cociente hl hr h0] at t
  have t2 := OrderedRing.mul_le_mul_of_nonneg_left t (show 0 ≤ M by grind)
  have e : M * (1 * (r * (M / b)⁻¹ - 1)) = b * r - M := by grind
  have e2 : b * (M / b) = M := by grind
  rw [e] at t2; rw [e2]; grind

/-- El logaritmo natural queda estrictamente por debajo de su tangente salvo en 1. -/
theorem lg_estricto (hl : EsLog lg 1) {x : α} (hx : 0 < x) (h1 : x ≠ 1) : lg x < x - 1 := by
  have h2n : (2 : α) ≠ 0 := by grind
  let y : α := (1 + x) / 2
  have hy2 : y * 2 = 1 + x := by show (1 + x) / 2 * 2 = _; grind
  have hy : 0 < y := by grind
  have hyn : y ≠ 0 := by grind
  have a1 := hl.tan hy
  have a2 := hl.tan (OrderedRing.mul_pos hx (inv_pos' hy))
  have a3 := hl.mul hy (OrderedRing.mul_pos hx (inv_pos' hy))
  have e : y * (x * y⁻¹) = x := by grind
  rw [e] at a3
  -- (x − 1) − (y − 1) − (x/y − 1) = (y − 1)²/y > 0
  have hne : y - 1 ≠ 0 := by grind
  have p : 0 < (y - 1) ^ 2 := OrderedRing.sq_pos hne
  have p2 := OrderedRing.mul_pos p (inv_pos' hy)
  have e2 : (y - 1) ^ 2 * y⁻¹ = (x - 1) - (y - 1) - (x * y⁻¹ - 1) := by
    have : x = y * 2 - 1 := by grind
    rw [this]; grind
  rw [e2] at p2; grind

/-- Proposición 6, unicidad: cualquier otro retén cuesta estrictamente más. -/
theorem proposicion6_unico (hl : EsLog lg 1) {b M r1 r : α} (hb : 0 < b) (hM : 0 < M) (hr1 : 0 < r1) (hr : 0 < r) (hne : r ≠ M / b) :
    coste6 lg b M r1 (M / b) < coste6 lg b M r1 r := by
  have hbn : b ≠ 0 := by grind
  have hMn : M ≠ 0 := by grind
  have h0 : 0 < M / b := by have := OrderedRing.mul_pos hM (inv_pos' hb); grind
  have h0n : M / b ≠ 0 := by grind
  unfold coste6
  rw [lg_cociente hl hr1 h0, lg_cociente hl hr1 hr]
  have hq : r * (M / b)⁻¹ ≠ 1 := by
    intro h; apply hne
    have : r * (M / b)⁻¹ * (M / b) = r := by grind
    rw [h] at this; grind
  have t := lg_estricto hl (OrderedRing.mul_pos hr (inv_pos' h0)) hq
  rw [lg_cociente hl hr h0] at t
  have t2 := (Field.IsOrdered.mul_lt_mul_iff_of_pos_left hM).mpr t
  have e : M * (r * (M / b)⁻¹ - 1) = b * r - M := by grind
  have e2 : b * (M / b) = M := by grind
  rw [e] at t2; rw [e2]; grind

/-- Proposición 6, con pérdida proporcional al déficit: J₂(r) = b·r + M·(lg(r₁/r) − 1 + r/r₁) tiene su mínimo donde
    1/r es la suma de 1/r₁ y de b/M; ese retén no supera r₁. -/
theorem proposicion6_proporcional (hl : EsLog lg 1) {b M r1 r ro : α} (hb : 0 < b) (hM : 0 < M) (hr1 : 0 < r1) (hr : 0 < r)
    (hro : 0 < ro) (hopt : ro⁻¹ = r1⁻¹ + b / M) :
    b * ro + M * (lg (r1 * ro⁻¹) - 1 + ro * r1⁻¹) ≤ b * r + M * (lg (r1 * r⁻¹) - 1 + r * r1⁻¹) ∧ ro ≤ r1 := by
  have hMn : M ≠ 0 := by grind
  have hrn : ro ≠ 0 := by grind
  have hr1n : r1 ≠ 0 := by grind
  have hbM : 0 < b / M := by have := OrderedRing.mul_pos hb (inv_pos' hM); grind
  constructor
  · rw [lg_cociente hl hr1 hro, lg_cociente hl hr1 hr]
    have t := hl.tan (OrderedRing.mul_pos hr (inv_pos' hro))
    rw [lg_cociente hl hr hro] at t
    have t2 := OrderedRing.mul_le_mul_of_nonneg_left t (show 0 ≤ M by grind)
    have e : M * (1 * (r * ro⁻¹ - 1)) = M * (r * r1⁻¹) + b * r - M := by rw [hopt]; grind
    have e2 : M * (ro * r1⁻¹) + b * ro = M := by
      have : ro * ro⁻¹ = 1 := by grind
      rw [hopt] at this; grind
    rw [e] at t2; grind
  · have h1 := OrderedRing.mul_nonneg (show 0 ≤ b / M by grind) (show 0 ≤ ro * r1 from (by have := OrderedRing.mul_pos hro hr1; grind))
    have h2 : ro⁻¹ * (ro * r1) = r1 := by grind
    have h3 : r1⁻¹ * (ro * r1) = ro := by grind
    rw [hopt] at h2; grind

/-- Canon: con capacidad limitada para retenes, si cada retén vale M_j/(b_j + ψ) con un mismo ψ ≥ 0 y entre todos agotan la
    capacidad R, ningún otro reparto que quepa en R cuesta menos. -/
theorem canon (hl : EsLog lg 1) {J : Type} (l : List J) (b M r1 r : J → α) {ψ R : α} (hψ : 0 ≤ ψ)
    (hb : ∀ j ∈ l, 0 < b j) (hM : ∀ j ∈ l, 0 < M j) (hr1 : ∀ j ∈ l, 0 < r1 j) (hr : ∀ j ∈ l, 0 < r j)
    (hR : suma l (fun j => M j / (b j + ψ)) = R) (hcabe : suma l r ≤ R) :
    suma l (fun j => coste6 lg (b j) (M j) (r1 j) (M j / (b j + ψ))) ≤ suma l (fun j => coste6 lg (b j) (M j) (r1 j) (r j)) := by
  have h : suma l (fun j => coste6 lg (b j) (M j) (r1 j) (M j / (b j + ψ)) + ψ * (M j / (b j + ψ)))
      ≤ suma l (fun j => coste6 lg (b j) (M j) (r1 j) (r j) + ψ * r j) := by
    apply suma_le; intro j hj
    have hbj := hb j hj
    have := proposicion6 hl (b := b j + ψ) (show 0 < b j + ψ by grind) (hM j hj) (hr1 j hj) (hr j hj)
    unfold coste6 at this ⊢; grind
  rw [suma_add, suma_add, suma_mul, suma_mul, hR] at h
  have := OrderedRing.mul_le_mul_of_nonneg_left hcabe hψ
  grind
end
end Ignorancia

/-
  Teorema 4 (del pasajero): regulación, rectificación, techo, caudal y límite; y corolario 2.
  El punto 4 (presupuesto) está en Contabilidad.lean.
-/

namespace Ignorancia
section
variable {α : Type} [Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [OrderedRing α]
variable {lg : α → α} {c : α}
variable {A B C : Type}

namespace Espacio
variable {W : Type} (S : Espacio α W)

/-- H(X∣Y), la entropía de X una vez conocida Y. -/
noncomputable def Hc (lg : α → α) (X : W → A) (Y : W → B) : α := S.H lg (fun ω => (X ω, Y ω)) - S.H lg Y
/-- I(X;Y∣Z), la información mutua de X e Y una vez conocida Z. -/
noncomputable def Ic (lg : α → α) (X : W → A) (Y : W → B) (Z : W → C) : α :=
  S.Hc lg X Z - S.Hc lg X (fun ω => (Y ω, Z ω))

/-- La definición por diferencia coincide con la habitual: media de −lg P(X∣Y). -/
theorem Hc_media (hl : EsLog lg c) (X : W → A) (Y : W → B) :
    S.Hc lg X Y = - suma S.casos (fun ω => S.w ω * lg (S.p (fun a => (X a, Y a)) ω * (S.p Y ω)⁻¹)) := by
  have : suma S.casos (fun ω => S.w ω * lg (S.p (fun a => (X a, Y a)) ω * (S.p Y ω)⁻¹))
      = suma S.casos (fun ω => S.w ω * lg (S.p (fun a => (X a, Y a)) ω)) - suma S.casos (fun ω => S.w ω * lg (S.p Y ω)) := by
    rw [← suma_sub]; apply suma_congr; intro ω hω
    have hn := S.nonneg ω hω
    by_cases hw : S.w ω = 0
    · rw [hw]; grind
    · have h1 := S.p_pos (fun a => (X a, Y a)) hω (show 0 < S.w ω by grind)
      have h2 := S.p_pos Y hω (show 0 < S.w ω by grind)
      have l1 := hl.mul (OrderedRing.mul_pos h1 (inv_pos' h2)) h2
      have e : S.p (fun a => (X a, Y a)) ω * (S.p Y ω)⁻¹ * S.p Y ω = S.p (fun a => (X a, Y a)) ω := by
        have : S.p Y ω ≠ 0 := by grind
        grind
      rw [e] at l1; rw [l1]; grind
  unfold Hc H; rw [this]; grind

/-- X e Y son independientes una vez conocida Z. -/
def IndepDado (X : W → A) (Y : W → B) (Z : W → C) : Prop :=
  ∀ x y z, S.P (fun ω => X ω = x ∧ Y ω = y ∧ Z ω = z) * S.P (fun ω => Z ω = z)
    = S.P (fun ω => X ω = x ∧ Z ω = z) * S.P (fun ω => Y ω = y ∧ Z ω = z)

theorem H_indepDado (hl : EsLog lg c) {X : W → A} {Y : W → B} {Z : W → C} (h : S.IndepDado X Y Z) :
    S.H lg (fun ω => (X ω, Y ω, Z ω)) + S.H lg Z = S.H lg (fun ω => (X ω, Z ω)) + S.H lg (fun ω => (Y ω, Z ω)) := by
  apply S.H_prod hl
  intro ω _
  have e1 : S.p (fun ω => (X ω, Y ω, Z ω)) ω = S.P (fun a => X a = X ω ∧ Y a = Y ω ∧ Z a = Z ω) :=
    suma_congr (fun a _ => si_congr (by simp) _)
  have e2 : S.p (fun ω => (X ω, Z ω)) ω = S.P (fun a => X a = X ω ∧ Z a = Z ω) :=
    suma_congr (fun a _ => si_congr (by simp) _)
  have e3 : S.p (fun ω => (Y ω, Z ω)) ω = S.P (fun a => Y a = Y ω ∧ Z a = Z ω) :=
    suma_congr (fun a _ => si_congr (by simp) _)
  rw [e1, e2, e3]; exact h (X ω) (Y ω) (Z ω)

section Regulacion
variable {Dm Bm Az Rm Em : Type}

/-- Teorema 4, punto 1 (regulación). La respuesta R = g(B, ξ) depende de D solo a través de B y de un azar ξ
    independiente de (D, B). Entonces H(E) ≥ H(D∣B) ≥ H(D) − lg V. -/
theorem teorema4_regulacion (hl : EsLog lg c) (D : W → Dm) (B : W → Bm) (ξ : W → Az)
    (g : Bm → Az → Rm) (f : Dm → Rm → Em)
    (hind : S.Indep (fun ω => (D ω, B ω)) ξ)
    (hf : ∀ r d d', f d r = f d' r → d = d')
    (vals : List Bm) (hv : ∀ ω ∈ S.casos, B ω ∈ vals) :
    S.Hc lg D B ≤ S.H lg (fun ω => f (D ω) (g (B ω) (ξ ω)))
    ∧ S.H lg D - lg (vals.length : α) ≤ S.Hc lg D B := by
  have h1 : S.H lg (fun ω => (f (D ω) (g (B ω) (ξ ω)), (B ω, ξ ω))) = S.H lg (fun ω => ((D ω, B ω), ξ ω)) := by
    apply S.H_congr; intro a b
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h, hB, hξ⟩
      rw [hB, hξ] at h
      exact ⟨⟨hf _ _ _ h, hB⟩, hξ⟩
    · rintro ⟨⟨hD, hB⟩, hξ⟩
      exact ⟨by rw [hD, hB, hξ], hB, hξ⟩
  have h2 := S.H_indep hl hind
  have h3 := S.H_indep hl (Indep.comp hind (fun x => x.2))
  have h4 := S.H_subad hl (fun ω => f (D ω) (g (B ω) (ξ ω))) (fun ω => (B ω, ξ ω))
  have h5 := S.H_le_card hl B vals hv
  have h6 : S.H lg D ≤ S.H lg (fun ω => (D ω, B ω)) := S.H_mono hl (fun a b h => congrArg Prod.fst h)
  rw [h1, h2] at h4
  have h3' : S.H lg (fun ω => (B ω, ξ ω)) = S.H lg B + S.H lg ξ := h3
  rw [h3'] at h4
  unfold Hc
  constructor <;> grind
end Regulacion

/-- Los t primeros valores de una sucesión de variables. -/
def hasta (X : Nat → W → A) : Nat → W → List A
  | 0, _ => []
  | t + 1, ω => X t ω :: hasta X t ω

/-- n mensajes tomados cada uno entre Q posibles llevan n·lg Q como máximo. -/
theorem H_hasta_le (hl : EsLog lg c) (X : Nat → W → A) (vals : List A) (hv : ∀ t, ∀ ω ∈ S.casos, X t ω ∈ vals) (n : Nat) :
    S.H lg (hasta X n) ≤ (n : α) * lg (vals.length : α) := by
  induction n with
  | zero =>
    have : S.H lg (hasta X 0) = 0 := S.H_const hl []
    rw [this, Semiring.natCast_zero]; grind
  | succ n ih =>
    have h1 : S.H lg (hasta X (n + 1)) = S.H lg (fun ω => (X n ω, hasta X n ω)) := by
      apply S.H_congr; intro a b; simp [hasta]
    have h2 := S.H_subad hl (X n) (hasta X n)
    have h3 := S.H_le_card hl (X n) vals (hv n)
    rw [h1, Semiring.natCast_succ]
    grind

section Rectificacion
variable {Vm Zm Ym Xm : Type}

/-- Teorema 4, punto 2 (rectificación). Mensajes Y₁, …, Yₙ y resultados X₁, …, Xₙ emitidos por turno; cada resultado,
    dados Z y todo lo anterior, no depende de la voluntad V. Entonces I(V;X∣Z) ≤ H(Y∣Z), con realimentación incluida. -/
theorem teorema4_rectificacion (hl : EsLog lg c) (V : W → Vm) (Z : W → Zm) (Y : Nat → W → Ym) (X : Nat → W → Xm) (n : Nat)
    (h : ∀ t, t < n → S.IndepDado V (X t) (fun ω => (Y t ω, hasta X t ω, hasta Y t ω, Z ω))) :
    S.Ic lg V (hasta X n) Z ≤ S.Hc lg (hasta Y n) Z := by
  -- paso principal, por inducción en el número de turnos
  have key : ∀ m, m ≤ n → S.H lg (fun ω => (V ω, Z ω)) + S.H lg (fun ω => (hasta X m ω, hasta Y m ω, Z ω))
      ≤ S.H lg (fun ω => (V ω, (hasta X m ω, hasta Y m ω, Z ω))) + S.H lg (fun ω => (hasta Y m ω, Z ω)) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [S.H_congr (X := fun ω => (hasta X 0 ω, hasta Y 0 ω, Z ω)) (Y := Z) (by intro a b; simp [hasta]),
        S.H_congr (X := fun ω => (hasta Y 0 ω, Z ω)) (Y := Z) (by intro a b; simp [hasta]),
        S.H_congr (X := fun ω => (V ω, (hasta X 0 ω, hasta Y 0 ω, Z ω))) (Y := fun ω => (V ω, Z ω)) (by intro a b; simp [hasta])]
      grind
    | succ m ih =>
      intro hm
      have ih := ih (by omega)
      let Q : W → Ym × List Xm × List Ym × Zm := fun ω => (Y m ω, hasta X m ω, hasta Y m ω, Z ω)
      have ci := S.H_indepDado hl (h m (by omega))
      -- lo ocurrido hasta m + 1 es (X m, Q)
      have e1 : S.H lg (fun ω => (hasta X (m + 1) ω, hasta Y (m + 1) ω, Z ω)) = S.H lg (fun ω => (X m ω, Q ω)) := by
        apply S.H_congr; intro a b
        show (X m a :: hasta X m a, Y m a :: hasta Y m a, Z a) = (X m b :: hasta X m b, Y m b :: hasta Y m b, Z b)
          ↔ (X m a, Y m a, hasta X m a, hasta Y m a, Z a) = (X m b, Y m b, hasta X m b, hasta Y m b, Z b)
        simp only [Prod.mk.injEq, List.cons.injEq]
        constructor
        · rintro ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩; exact ⟨a1, a3, a2, a4, a5⟩
        · rintro ⟨a1, a3, a2, a4, a5⟩; exact ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩
      have e2 : S.H lg (fun ω => (V ω, (hasta X (m + 1) ω, hasta Y (m + 1) ω, Z ω))) = S.H lg (fun ω => (V ω, X m ω, Q ω)) := by
        apply S.H_congr; intro a b
        show (V a, (X m a :: hasta X m a, Y m a :: hasta Y m a, Z a)) = (V b, (X m b :: hasta X m b, Y m b :: hasta Y m b, Z b))
          ↔ (V a, X m a, Y m a, hasta X m a, hasta Y m a, Z a) = (V b, X m b, Y m b, hasta X m b, hasta Y m b, Z b)
        simp only [Prod.mk.injEq, List.cons.injEq]
        constructor
        · rintro ⟨a0, ⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩; exact ⟨a0, a1, a3, a2, a4, a5⟩
        · rintro ⟨a0, a1, a3, a2, a4, a5⟩; exact ⟨a0, ⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩
      have e3 : S.H lg (fun ω => (hasta Y (m + 1) ω, Z ω)) = S.H lg (fun ω => (Y m ω, (hasta Y m ω, Z ω))) := by
        apply S.H_congr; intro a b
        show (Y m a :: hasta Y m a, Z a) = (Y m b :: hasta Y m b, Z b) ↔ (Y m a, (hasta Y m a, Z a)) = (Y m b, (hasta Y m b, Z b))
        simp only [Prod.mk.injEq, List.cons.injEq]
        constructor
        · rintro ⟨⟨a1, a2⟩, a3⟩; exact ⟨a1, a2, a3⟩
        · rintro ⟨a1, a2, a3⟩; exact ⟨⟨a1, a2⟩, a3⟩
      -- condicionar no aumenta la entropía
      have sm : S.H lg Q + S.H lg (fun ω => (hasta Y m ω, Z ω))
          ≤ S.H lg (fun ω => (Y m ω, (hasta Y m ω, Z ω))) + S.H lg (fun ω => (hasta X m ω, hasta Y m ω, Z ω)) :=
        S.H_submod hl (Y m) (hasta X m) (fun ω => (hasta Y m ω, Z ω))
      have mo : S.H lg (fun ω => (V ω, (hasta X m ω, hasta Y m ω, Z ω))) ≤ S.H lg (fun ω => (V ω, Q ω)) := by
        apply S.H_mono hl; intro a b hab
        have hab' : (V a, Y m a, hasta X m a, hasta Y m a, Z a) = (V b, Y m b, hasta X m b, hasta Y m b, Z b) := hab
        simp only [Prod.mk.injEq] at hab' ⊢
        exact ⟨hab'.1, hab'.2.2⟩
      rw [e1, e2, e3]
      have ci' : S.H lg (fun ω => (V ω, X m ω, Q ω)) + S.H lg Q
          = S.H lg (fun ω => (V ω, Q ω)) + S.H lg (fun ω => (X m ω, Q ω)) := ci
      grind
  have k := key n (Nat.le_refl n)
  -- I(V;X∣Z) ≤ I(V;X,Y∣Z)
  have sm := S.H_submod hl V (hasta Y n) (fun ω => (hasta X n ω, Z ω))
  have e1 : S.H lg (fun ω => (V ω, hasta Y n ω, (hasta X n ω, Z ω))) = S.H lg (fun ω => (V ω, (hasta X n ω, hasta Y n ω, Z ω))) := by
    apply S.H_congr; intro a b; simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨a1, a2, a3, a4⟩; exact ⟨a1, a3, a2, a4⟩
    · rintro ⟨a1, a3, a2, a4⟩; exact ⟨a1, a2, a3, a4⟩
  have e2 : S.H lg (fun ω => (hasta Y n ω, (hasta X n ω, Z ω))) = S.H lg (fun ω => (hasta X n ω, hasta Y n ω, Z ω)) := by
    apply S.H_congr; intro a b; simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨a2, a3, a4⟩; exact ⟨a3, a2, a4⟩
    · rintro ⟨a3, a2, a4⟩; exact ⟨a2, a3, a4⟩
  rw [e1, e2] at sm
  unfold Ic Hc
  grind

/-- Teorema 4, punto 3, última frase: n mensajes entre Q posibles dan H(Y∣Z) ≤ n·lg Q. -/
theorem teorema4_mensajes (hl : EsLog lg c) (Z : W → Zm) (Y : Nat → W → Ym) (vals : List Ym)
    (hv : ∀ t, ∀ ω ∈ S.casos, Y t ω ∈ vals) (n : Nat) : S.Hc lg (hasta Y n) Z ≤ (n : α) * lg (vals.length : α) := by
  have h1 := S.H_subad hl (hasta Y n) Z
  have h2 := S.H_hasta_le hl Y vals hv n
  unfold Hc; grind
end Rectificacion

section Gobierno
variable {Dm Fm Az Qm Om Rm Em : Type}

/-- Transcripción de n ocasiones de uso, de todas las personas y todas las interfaces, en orden. Cada petición depende de lo
    anterior y del azar x; cada indicación, de la parte visible v, de lo anterior, de la petición y del azar. -/
def transcripcion (pide : Nat → List (Qm × Om) → Az → Qm) (indica : Nat → Fm → List (Qm × Om) → Qm → Az → Om)
    (v : Fm) (x : Az) : Nat → List (Qm × Om)
  | 0 => []
  | t + 1 =>
    (pide t (transcripcion pide indica v x t) x,
      indica t v (transcripcion pide indica v x t) (pide t (transcripcion pide indica v x t) x) x)
    :: transcripcion pide indica v x t

/-- Teorema 4, punto 3 (techo). Si nadie ve de D más que F = φ(D), entonces H(E) ≥ H(D) − H(F), con cualquier número
    de personas y de ocasiones y cualquier manera de elegir las peticiones. -/
theorem teorema4_techo (hl : EsLog lg c) (D : W → Dm) (φ : Dm → Fm) (ξ : W → Az) (hind : S.Indep D ξ)
    (pide : Nat → List (Qm × Om) → Az → Qm) (indica : Nat → Fm → List (Qm × Om) → Qm → Az → Om) (n : Nat)
    (g : List (Qm × Om) → Az → Rm) (f : Dm → Rm → Em) (hf : ∀ r d d', f d r = f d' r → d = d') :
    S.H lg D - S.H lg (fun ω => φ (D ω))
      ≤ S.H lg (fun ω => f (D ω) (g (transcripcion pide indica (φ (D ω)) (ξ ω) n) (ξ ω))) := by
  have h1 : S.H lg (fun ω => (f (D ω) (g (transcripcion pide indica (φ (D ω)) (ξ ω) n) (ξ ω)), (φ (D ω), ξ ω)))
      = S.H lg (fun ω => (D ω, ξ ω)) := by
    apply S.H_congr; intro a b
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨h, hF, hξ⟩
      rw [hF, hξ] at h
      exact ⟨hf _ _ _ h, hξ⟩
    · rintro ⟨hD, hξ⟩
      exact ⟨by rw [hD, hξ], by rw [hD], hξ⟩
  have h2 := S.H_indep hl hind
  have h3 := S.H_subad hl (fun ω => f (D ω) (g (transcripcion pide indica (φ (D ω)) (ξ ω) n) (ξ ω))) (fun ω => (φ (D ω), ξ ω))
  have h4 := S.H_subad hl (fun ω => φ (D ω)) ξ
  rw [h1, h2] at h3
  grind

/-- La indicación recibida en la ocasión t. -/
def indicacion (pide : Nat → List (Qm × Om) → Az → Qm) (indica : Nat → Fm → List (Qm × Om) → Qm → Az → Om)
    (F : W → Fm) (ξ : W → Az) (t : Nat) (ω : W) : Om :=
  indica t (F ω) (transcripcion pide indica (F ω) (ξ ω) t) (pide t (transcripcion pide indica (F ω) (ξ ω) t) (ξ ω)) (ξ ω)

/-- Con el azar fijado, las indicaciones bastan para reconstruir la transcripción entera. -/
theorem reconstruye (pide : Nat → List (Qm × Om) → Az → Qm) (indica : Nat → Fm → List (Qm × Om) → Qm → Az → Om)
    (F : W → Fm) (ξ : W → Az) {a b : W} (hξ : ξ a = ξ b) (n : Nat)
    (h : hasta (indicacion pide indica F ξ) n a = hasta (indicacion pide indica F ξ) n b) :
    transcripcion pide indica (F a) (ξ a) n = transcripcion pide indica (F b) (ξ b) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [hasta, List.cons.injEq] at h
    have h2 := ih h.2
    have h1 := h.1
    show (pide n (transcripcion pide indica (F a) (ξ a) n) (ξ a), indicacion pide indica F ξ n a) :: transcripcion pide indica (F a) (ξ a) n
      = (pide n (transcripcion pide indica (F b) (ξ b) n) (ξ b), indicacion pide indica F ξ n b) :: transcripcion pide indica (F b) (ξ b) n
    rw [h1, h2, hξ]

/-- Teorema 4, punto 3 (caudal). Con O indicaciones posibles por ocasión, H(E) ≥ H(D) − n·lg O. -/
theorem teorema4_caudal (hl : EsLog lg c) (D : W → Dm) (φ : Dm → Fm) (ξ : W → Az) (hind : S.Indep D ξ)
    (pide : Nat → List (Qm × Om) → Az → Qm) (indica : Nat → Fm → List (Qm × Om) → Qm → Az → Om) (n : Nat)
    (vals : List Om) (hO : ∀ t v h q x, indica t v h q x ∈ vals)
    (g : List (Qm × Om) → Az → Rm) (f : Dm → Rm → Em) (hf : ∀ r d d', f d r = f d' r → d = d') :
    S.H lg D - (n : α) * lg (vals.length : α)
      ≤ S.H lg (fun ω => f (D ω) (g (transcripcion pide indica (φ (D ω)) (ξ ω) n) (ξ ω))) := by
  let F : W → Fm := fun ω => φ (D ω)
  let I : W → List Om := hasta (indicacion pide indica F ξ) n
  have h1 : S.H lg (fun ω => (D ω, ξ ω))
      ≤ S.H lg (fun ω => (f (D ω) (g (transcripcion pide indica (φ (D ω)) (ξ ω) n) (ξ ω)), (I ω, ξ ω))) := by
    apply S.H_mono hl; intro a b hab
    simp only [Prod.mk.injEq] at hab ⊢
    obtain ⟨h, hI, hξ⟩ := hab
    have ht : transcripcion pide indica (φ (D a)) (ξ a) n = transcripcion pide indica (φ (D b)) (ξ b) n :=
      reconstruye pide indica F ξ hξ n hI
    rw [ht, hξ] at h
    exact ⟨hf _ _ _ h, hξ⟩
  have h2 := S.H_indep hl hind
  have h3 := S.H_subad hl (fun ω => f (D ω) (g (transcripcion pide indica (φ (D ω)) (ξ ω) n) (ξ ω))) (fun ω => (I ω, ξ ω))
  have h4 := S.H_subad hl I ξ
  have h5 : S.H lg I ≤ (n : α) * lg (vals.length : α) :=
    S.H_hasta_le hl (indicacion pide indica F ξ) vals (fun t ω _ => hO _ _ _ _ _) n
  rw [h2] at h1
  grind

/-- Corolario 2 (leer también gasta capacidad). Cada persona reparte su capacidad k entre lo que posee, las interfaces que usa
    y las ocasiones que atiende: s(p) + ι·u(p) + a·o(p) ≤ k. Nadie posee un saber sobre ningún dominio, y por eso las
    respuestas salen solo de la transcripción; las interfaces pueden dejarlo ver todo. Entonces la variedad que entre todos
    retiran del conjunto de los dominios no supera (N·k/a)·lg O. Los dominios no tienen por qué ser independientes. -/
theorem corolario2 {Per Sab : Type} (A : Asignacion Per Sab) (o : Per → Nat) {ι k a : α} (hι : 0 ≤ ι) (ha : 0 < a)
    (hk : ∀ p ∈ A.personas, A.s p + ι * A.u p + a * (o p : α) ≤ k)
    (hl : EsLog lg c) {J : Type} {Dj Rj Ej : J → Type} (D : W → (j : J) → Dj j) (ξ : W → Az) (hind : S.Indep D ξ)
    (pide : Nat → List (Qm × Om) → Az → Qm) (indica : Nat → ((j : J) → Dj j) → List (Qm × Om) → Qm → Az → Om)
    (vals : List Om) (hO : ∀ t v h q x, indica t v h q x ∈ vals)
    (g : List (Qm × Om) → Az → (j : J) → Rj j) (f : (j : J) → Dj j → Rj j → Ej j)
    (hf : ∀ j r d d', f j d r = f j d' r → d = d') :
    S.H lg D - S.H lg (fun ω j => f j (D ω j) (g (transcripcion pide indica (D ω) (ξ ω) (A.personas.map o).sum) (ξ ω) j))
      ≤ A.N * k / a * lg (vals.length : α) := by
  -- el total de ocasiones cabe en N·k/a
  have hsum : ∀ l : List Per, (((l.map o).sum : Nat) : α) = suma l (fun p => (o p : α)) := by
    intro l; induction l with
    | nil => simp only [List.map_nil, List.sum_nil, suma_nil, Semiring.natCast_zero]
    | cons p l ih => simp only [List.map_cons, List.sum_cons, suma_cons, Semiring.natCast_add, ih]
  have hn : (((A.personas.map o).sum : Nat) : α) ≤ A.N * k / a := by
    apply le_div_de ha
    have h1 : suma A.personas (fun p => a * (o p : α)) ≤ suma A.personas (fun _ => k) := by
      apply suma_le; intro p hp
      have := hk p hp
      have h2 : (0 : α) ≤ A.s p := A.s_nonneg p
      have h3 : 0 ≤ ι * A.u p := OrderedRing.mul_nonneg hι (A.u_nonneg p)
      grind
    rw [suma_mul, suma_const, ← hsum] at h1
    have : (A.N : α) = (A.personas.length : α) := rfl
    rw [this]; grind
  have hc := S.teorema4_caudal hl D (fun d => d) ξ hind pide indica (A.personas.map o).sum vals hO g
    (fun d r j => f j (d j) (r j)) (by
      intro r d d' h; funext j; exact hf j (r j) _ _ (congrFun h j))
  -- hay al menos una indicación posible, así que lg O ≥ 0
  have hO1 : 0 ≤ lg (vals.length : α) := by
    have hne : S.casos ≠ [] := by
      intro h; have := S.total; rw [h] at this; simp only [suma_nil] at this; grind
    obtain ⟨ω, hω⟩ := List.exists_mem_of_ne_nil _ hne
    have hm := hO 0 (D ω) [] (pide 0 [] (ξ ω)) (ξ ω)
    have h1 : 1 ≤ vals.length := List.length_pos_of_mem hm
    apply lg_nonneg hl
    have := OrderedRing.natCast_le_natCast_of_le (R := α) _ _ h1
    rw [Semiring.natCast_one] at this; exact this
  have := OrderedRing.mul_le_mul_of_nonneg_right hn hO1
  grind
end Gobierno

section Limite
variable {Per Sab Dm Fm Az Qm Om Rm Em : Type}

/-- Teorema 4, punto 5 (límite). Por (U) y (P), en un dominio sobre el que nadie posee el saber la respuesta sale solo de las
    interfaces. Si nadie posee ningún saber, en todo dominio H(E) ≥ H(D) − H(F). -/
theorem teorema4_limite (hl : EsLog lg c) (A : Asignacion Per Sab)
    (D : Sab → W → Dm) (φ : Sab → Dm → Fm) (E : Sab → W → Em)
    (hUP : ∀ j ∈ A.saberes, (∀ p ∈ A.personas, A.posee p j = false) →
      ∃ (ξ : W → Az) (pide : Nat → List (Qm × Om) → Az → Qm) (indica : Nat → Fm → List (Qm × Om) → Qm → Az → Om)
        (n : Nat) (g : List (Qm × Om) → Az → Rm) (f : Dm → Rm → Em),
        S.Indep (D j) ξ ∧ (∀ r d d', f d r = f d' r → d = d')
        ∧ ∀ ω, E j ω = f (D j ω) (g (transcripcion pide indica (φ j (D j ω)) (ξ ω) n) (ξ ω)))
    (hnadie : ∀ p ∈ A.personas, ∀ j ∈ A.saberes, A.posee p j = false) :
    ∀ j ∈ A.saberes, S.H lg (D j) - S.H lg (fun ω => φ j (D j ω)) ≤ S.H lg (E j) := by
  intro j hj
  obtain ⟨ξ, pide, indica, n, g, f, hind, hf, hE⟩ := hUP j hj (fun p hp => hnadie p hp j hj)
  have h := S.teorema4_techo hl (D j) (φ j) ξ hind pide indica n g f hf
  have : E j = fun ω => f (D j ω) (g (transcripcion pide indica (φ j (D j ω)) (ξ ω) n) (ξ ω)) := funext hE
  rw [this]; exact h
end Limite
end Espacio
end
end Ignorancia

/-
  Contraste: la redacción del corolario 2 anterior a la versión 6.1 (presupuesto que cuenta interfaces y no ocasiones) es falsa.
  Una persona, una interfaz, dos ocasiones de uso y dos preguntas de sí o no retiran 2 bits donde esa redacción permitía 1.
  El mismo ejemplo muestra que las hipótesis del teorema 4 se pueden cumplir y que la cota del caudal se alcanza.
-/

namespace Ignorancia
section
variable {α : Type} [Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [OrderedRing α]
variable {lg : α → α} {c : α}

theorem lg_dos_pos (hl : EsLog lg c) : 0 < lg 2 := by
  have h := hl.tan (x := 2⁻¹) (inv_pos' (by grind))
  have m := hl.mul (x := 2) (y := 2⁻¹) (by grind) (inv_pos' (by grind))
  have e : (2 : α) * 2⁻¹ = 1 := by grind
  rw [e, lg_uno hl] at m
  have hc := hl.pos
  have h2 : (2 : α)⁻¹ - 1 = - (2⁻¹) := by grind
  have p := OrderedRing.mul_pos hc (inv_pos' (show (0 : α) < 2 by grind))
  rw [h2] at h; grind

/-- Cuatro casos equiprobables. -/
def cuatro : Espacio α (Bool × Bool) where
  casos := [(false, false), (false, true), (true, false), (true, true)]
  w := fun _ => 4⁻¹
  nonneg := fun _ _ => by have := inv_pos' (show (0 : α) < 4 by grind); grind
  total := by simp only [suma_cons, suma_nil]; grind

/-- Una persona que no posee nada y usa una interfaz. -/
def una : Asignacion Unit Unit where
  personas := [()]
  saberes := [()]
  posee := fun _ _ => false
  usa := fun _ _ => true

/-- Se pregunta primero por un bit y luego por el otro. -/
def pideBit : Nat → List (Unit × Bool) → Unit → Unit := fun _ _ _ => ()
def indicaBit : Nat → (Bool × Bool) → List (Unit × Bool) → Unit → Unit → Bool := fun t v _ _ _ => if t = 0 then v.1 else v.2
def responde : List (Unit × Bool) → Unit → Bool × Bool
  | [(_, b), (_, a)], _ => (a, b)
  | _, _ => (false, false)
def corrige (d r : Bool × Bool) : Bool × Bool := (d.1 ^^ r.1, d.2 ^^ r.2)

theorem contraejemplo (hl : EsLog lg c) :
    -- la persona cumple (V1) con ι = k = 1
    (una.V1 (1 : α) 1)
    -- se cumplen las hipótesis del punto 3 del teorema 4
    ∧ (cuatro (α := α)).Indep (fun ω => ω) (fun _ => ()) ∧ (∀ r d d', corrige d r = corrige d' r → d = d')
    -- con dos ocasiones se retiran 2·lg 2, que es justo lo que permite el caudal
    ∧ (cuatro (α := α)).H lg (fun ω => ω)
        - (cuatro (α := α)).H lg (fun ω => corrige ω (responde (Espacio.transcripcion pideBit indicaBit ω () 2) ())) = 2 * lg 2
    -- y es más de lo que permitía la redacción anterior: (N·k/a)·lg O con N = k = a = 1 y O = 2
    ∧ ¬ (2 * lg 2 ≤ (una.N : α) * 1 / 1 * lg 2) := by
  have hpos := lg_dos_pos hl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p _; simp only [Asignacion.s, Asignacion.u, una, suma_cons, suma_nil, ind]; grind
  · intro Q R
    have hT := (cuatro (α := α)).total
    by_cases h : R ()
    · have e1 : (cuatro (α := α)).P (fun ω => Q ω ∧ R ()) = (cuatro (α := α)).P (fun ω => Q ω) :=
        suma_congr (fun a _ => si_congr (by simp [h]) _)
      have e2 : (cuatro (α := α)).P (fun _ => R ()) = 1 := by
        rw [← hT]; exact suma_congr (fun a _ => si_pos h _)
      rw [e1, e2]; grind
    · have e1 : (cuatro (α := α)).P (fun ω => Q ω ∧ R ()) = 0 :=
        (suma_congr (fun a _ => si_neg (by simp [h]) _)).trans (suma_cero (α := α) _)
      have e2 : (cuatro (α := α)).P (fun _ => R ()) = 0 :=
        (suma_congr (fun a _ => si_neg h _)).trans (suma_cero (α := α) _)
      rw [e1, e2]; grind
  · rintro ⟨r1, r2⟩ ⟨a1, a2⟩ ⟨b1, b2⟩; cases r1 <;> cases r2 <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp [corrige]
  · have hE : (fun ω : Bool × Bool => corrige ω (responde (Espacio.transcripcion pideBit indicaBit ω () 2) ())) = fun _ => (false, false) := by
      funext ⟨a, b⟩; cases a <;> cases b <;> rfl
    rw [hE, Espacio.H_const _ hl]
    have hp : ∀ ω : Bool × Bool, (cuatro (α := α)).p (fun ω => ω) ω = 4⁻¹ := by
      rintro ⟨a, b⟩
      show suma [(false, false), (false, true), (true, false), (true, true)] (fun x => si (x = (a, b)) (4⁻¹ : α)) = 4⁻¹
      cases a <;> cases b <;> simp [si] <;> grind
    have h4 : lg (4⁻¹ : α) = - (2 * lg 2) := by
      have p2 : (0 : α) < 2 := by grind
      have p4 : (0 : α) < 4 := by grind
      have m1 := hl.mul p2 p2
      have m2 := hl.mul p4 (inv_pos' p4)
      have e1 : (2 : α) * 2 = 4 := by grind
      have e2 : (4 : α) * 4⁻¹ = 1 := by grind
      rw [e1] at m1; rw [e2, lg_uno hl] at m2; grind
    unfold Espacio.H
    rw [suma_congr (fun ω _ => by rw [hp ω, h4])]
    show - suma [(false, false), (false, true), (true, false), (true, true)] (fun _ => (4⁻¹ : α) * -(2 * lg 2)) - 0 = _
    simp only [suma_cons, suma_nil]; grind
  · have : (una.N : α) = 1 := by show (([()] : List Unit).length : α) = 1; rw [List.length_singleton, Semiring.natCast_one]
    rw [this]; grind
end
end Ignorancia

/-
  El teorema de la ignorancia fértil: la conjunción de las cuatro relaciones del resumen, en un solo enunciado.
-/

namespace Ignorancia
section
variable {α : Type} [Field α] [LE α] [LT α] [Std.LawfulOrderLT α] [Std.IsLinearOrder α] [OrderedRing α]

/-- El teorema de la ignorancia fértil. Una asignación A de N personas y K saberes cumple el presupuesto (V1) con el coste
    efectivo de uso ι = i·E[C(n)] del teorema 2. Entonces valen las cuatro relaciones. -/
theorem ignorancia_fertil {P Sb : Type} (A : Asignacion P Sb) (hN : 0 < (A.N : α)) (hK : 0 < (A.K : α))
    {k i lam : α} (β n : Nat) (hi : 0 ≤ i) (hl : 0 ≤ lam) (h1 : A.V1 (i * med (cierre lam β n)) k) :
    let ι : α := i * med (cierre lam β n)
    -- (I) Dilución: σ = s/K = r/N, y nadie posee más de k/K
    ((suma A.personas (fun p => (A.s p : α)) / A.N) / A.K = (suma A.saberes (fun j => (A.r j : α)) / A.K) / A.N
      ∧ ∀ p ∈ A.personas, A.s p / A.K ≤ k / A.K)
    -- (II) Capacidad: K ≤ (N/ρ)·(k − ι·c)/(1 + ι·φ), con i ≤ ι ≤ i/(1 − λβ) si λβ < 1
    ∧ (∀ (insumo : Sb → Sb → Bool) (ρ c φ : α), 0 < ρ → 0 ≤ φ →
        suma A.personas (fun p => (A.b insumo p : α)) = φ * suma A.personas (fun p => A.s p) →
        A.V2 ρ → A.V3 insumo → A.V4 insumo c → A.K ≤ (A.N / ρ) * ((k - ι * c) / (1 + ι * φ)))
    ∧ (i ≤ ι ∧ (lam * (β : α) < 1 → ι ≤ i / (1 - lam * (β : α))))
    -- (III) Cobertura: χ ≤ mín{1, N·k/(ρ·K)}, haya o no máquinas
    ∧ (∀ (ρ : α) (cubierto : Sb → Bool), 0 < ρ → (∀ j ∈ A.saberes, cubierto j = true → ρ ≤ A.r j) →
        suma A.saberes (fun j => (ind (cubierto j) : α)) / A.K ≤ 1
        ∧ suma A.saberes (fun j => (ind (cubierto j) : α)) / A.K ≤ A.N * k / (ρ * A.K))
    -- (IV) Control
    ∧ (∀ {lg : α → α} {c : α}, EsLog lg c → ∀ {W : Type} (S : Espacio α W),
        -- H(E) ≥ H(D) − lg V
        (∀ {Dm Bm Az Rm Em : Type} (D : W → Dm) (B : W → Bm) (ξ : W → Az) (g : Bm → Az → Rm) (f : Dm → Rm → Em) (vals : List Bm),
          S.Indep (fun ω => (D ω, B ω)) ξ → (∀ r d d', f d r = f d' r → d = d') → (∀ ω ∈ S.casos, B ω ∈ vals) →
          S.H lg D - lg (vals.length : α) ≤ S.H lg (fun ω => f (D ω) (g (B ω) (ξ ω))))
        -- I(V;X∣Z) ≤ H(Y∣Z)
        ∧ (∀ {Vm Zm Ym Xm : Type} (V : W → Vm) (Z : W → Zm) (Y : Nat → W → Ym) (X : Nat → W → Xm) (t : Nat),
          (∀ s, s < t → S.IndepDado V (X s) (fun ω => (Y s ω, Espacio.hasta X s ω, Espacio.hasta Y s ω, Z ω))) →
          S.Ic lg V (Espacio.hasta X t) Z ≤ S.Hc lg (Espacio.hasta Y t) Z)
        -- H(E) ≥ H(D) − H(F) sin poseedor humano
        ∧ (∀ {Dm Fm Az Qm Om Rm Em : Type} (D : W → Dm) (φ : Dm → Fm) (ξ : W → Az)
            (pide : Nat → List (Qm × Om) → Az → Qm) (indica : Nat → Fm → List (Qm × Om) → Qm → Az → Om) (t : Nat)
            (g : List (Qm × Om) → Az → Rm) (f : Dm → Rm → Em),
          S.Indep D ξ → (∀ r d d', f d r = f d' r → d = d') →
          S.H lg D - S.H lg (fun ω => φ (D ω))
            ≤ S.H lg (fun ω => f (D ω) (g (Espacio.transcripcion pide indica (φ (D ω)) (ξ ω) t) (ξ ω))))) := by
  intro ι
  -- E[C(n)] ≥ 1
  have hx0 : 0 ≤ lam * (β : α) := OrderedRing.mul_nonneg hl OrderedRing.natCast_nonneg
  have hm1 : 1 ≤ med (cierre lam β n) := by
    rw [teorema2_media]
    have := le_suma_de_mem (l := List.range (n + 1)) (f := fun l => (lam * (β : α)) ^ l) (fun l _ => pow_nonneg' hx0 l) (x := 0) (by simp)
    simp only [Semiring.pow_zero] at this; exact this
  have hι1 : i ≤ ι := by
    have := OrderedRing.mul_le_mul_of_nonneg_left hm1 hi
    show i ≤ i * med (cierre lam β n); grind
  have hι : 0 ≤ ι := by grind
  refine ⟨⟨A.proposicion1_medias, fun p hp => A.proposicion1_individual hι hK h1 p hp⟩, ?_, ⟨hι1, ?_⟩, ?_, ?_⟩
  · intro insumo ρ c φ hρ hφ hφe h2 h3 h4
    exact A.teorema1_frontera hι hρ hφ hφe h1 h2 h3 h4
  · intro hx; exact (teorema2_subcritico β n hl hi hx).1
  · intro ρ cubierto hρ hc
    have h := A.teorema3 hι hρ hN hK h1 cubierto hc
    exact ⟨h.2.2, Std.le_trans h.1 h.2.1⟩
  · intro lg c hlg W S
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _ _ _ D B ξ g f vals hind hf hv
      have h := S.teorema4_regulacion hlg D B ξ g f hind hf vals hv
      exact Std.le_trans h.2 h.1
    · intro _ _ _ _ V Z Y X t h; exact S.teorema4_rectificacion hlg V Z Y X t h
    · intro _ _ _ _ _ _ _ D φ ξ pide indica t g f hind hf; exact S.teorema4_techo hlg D φ ξ hind pide indica t g f hf
end
end Ignorancia

/- De qué axiomas depende cada resultado -/
#print axioms Ignorancia.ignorancia_fertil
#print axioms Ignorancia.Asignacion.proposicion1
#print axioms Ignorancia.Asignacion.proposicion1_tamaños
#print axioms Ignorancia.Asignacion.proposicion1_medias
#print axioms Ignorancia.Asignacion.proposicion1_individual
#print axioms Ignorancia.Asignacion.teorema1_conservacion
#print axioms Ignorancia.Asignacion.teorema1_cota
#print axioms Ignorancia.Asignacion.teorema1_frontera
#print axioms Ignorancia.teorema1_alcanzable
#print axioms Ignorancia.lema1
#print axioms Ignorancia.lema1_asignacion
#print axioms Ignorancia.teorema2_media
#print axioms Ignorancia.teorema2_subcritico
#print axioms Ignorancia.teorema2_limite
#print axioms Ignorancia.teorema2_critico
#print axioms Ignorancia.teorema2_supercritico
#print axioms Ignorancia.teorema2_profundidad
#print axioms Ignorancia.teorema2_ley
#print axioms Ignorancia.teorema2_ley_interfaces
#print axioms Ignorancia.teorema2_varianza
#print axioms Ignorancia.teorema2_varianza_limite
#print axioms Ignorancia.teorema2_margen
#print axioms Ignorancia.corolario1
#print axioms Ignorancia.teorema2bis_reserva
#print axioms Ignorancia.teorema2bis_media_de_los_peores
#print axioms Ignorancia.teorema2bis_cotas
#print axioms Ignorancia.teorema2bis_scarf
#print axioms Ignorancia.teorema2bis_uno
#print axioms Ignorancia.teorema2bis_capacidad
#print axioms Ignorancia.pi_crece_con_lambda
#print axioms Ignorancia.carga_media_total
#print axioms Ignorancia.carga_si_falla_todo
#print axioms Ignorancia.proposicion2_forma
#print axioms Ignorancia.proposicion2_monotona
#print axioms Ignorancia.proposicion2_converge
#print axioms Ignorancia.Asignacion.teorema3
#print axioms Ignorancia.proposicion4_entrada
#print axioms Ignorancia.proposicion4_histeresis
#print axioms Ignorancia.proposicion5_sin_humanos
#print axioms Ignorancia.proposicion5_estacionario
#print axioms Ignorancia.proposicion5_autonoma
#print axioms Ignorancia.Espacio.teorema4_regulacion
#print axioms Ignorancia.Espacio.teorema4_rectificacion
#print axioms Ignorancia.Espacio.teorema4_techo
#print axioms Ignorancia.Espacio.teorema4_caudal
#print axioms Ignorancia.Espacio.teorema4_mensajes
#print axioms Ignorancia.Asignacion.teorema4_presupuesto
#print axioms Ignorancia.Asignacion.teorema4_presupuesto_tamaños
#print axioms Ignorancia.Espacio.teorema4_limite
#print axioms Ignorancia.Espacio.corolario2
#print axioms Ignorancia.contraejemplo
#print axioms Ignorancia.proposicion6
#print axioms Ignorancia.proposicion6_unico
#print axioms Ignorancia.proposicion6_proporcional
#print axioms Ignorancia.canon
