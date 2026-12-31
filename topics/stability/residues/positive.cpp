// At N=2 the known five-gate circuit must survive. Its two ports have
// the equal masks 26135. Use the actual lookup and traversal code.
#define main verify_driver
#include "verify.cpp"
#undef main
int main(){
  init(2,7);
  assert(target);
  prepare();
  make_trip();
  const Shape &s=cases5[45];
  assert(s.n==5&&s.index==46&&s.ports==2&&s.freedom==4);
  assert(s.row[0]==26135&&s.row[1]==26135);
  bool hit=testseven::check(s);
  std::set<int> carry;
  testseven::finish(carry);
  if(!hit&&!carry.count(46))return 1;
  std::puts("\nOK: the even five-gate circuit is not excluded.");
  return 0;
}
